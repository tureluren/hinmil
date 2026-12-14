// The playground (site/playground/): its browser build of the language
// server, run in a worker-like sandbox, on every example it offers.
//
// Conventions in an example (as on the landing page):
//   // ✗ message   the line above gets a diagnostic containing `message`
//                  ("…" skips text); every other error fails the test
//   // → T         the hover on the binding above shows type T

import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import { buildPlayground } from '../../scripts/build-playground';
import { PlaygroundWorker } from '../helpers/playgroundHarness';

interface Example { id: string; title: string; description: string; code: string }

const outDir = fs.mkdtempSync(path.join(os.tmpdir(), 'hinmil-playground-'));
let worker: PlaygroundWorker;
let examples: Example[];

beforeAll(async () => {
  await buildPlayground(outDir);
  const sandbox: { window: { HINMIL_EXAMPLES?: Example[] } } = { window: {} };
  new Function('window', fs.readFileSync(path.join(outDir, 'examples.js'), 'utf8'))(sandbox.window);
  examples = sandbox.window.HINMIL_EXAMPLES!;
  worker = new PlaygroundWorker(path.join(outDir, 'worker.js'));
  await worker.start();
}, 60_000);

afterAll(() => {
  worker?.dispose();
  fs.rmSync(outDir, { recursive: true, force: true });
});

const exampleIds = ['start', 'objects', 'nulls', 'async', 'react', 'infer', 'curried', 'pipe', 'maybe', 'either', 'functor'];

describe('playground build', () => {
  it('bundles no Node built-ins', () => {
    const bundle = fs.readFileSync(path.join(outDir, 'worker.js'), 'utf8');
    expect(bundle).not.toMatch(/require\(["'](fs|path|url|child_process|os)["']\)/);
  });

  it('offers the landing-page examples, hero first', () => {
    expect(examples.map(e => e.id).slice(0, exampleIds.length)).toEqual(exampleIds);
    for (const e of examples) {
      expect(e.title).not.toBe('');
      expect(e.description).not.toBe('');
    }
  });
});

describe('playground examples', () => {
  it.each(exampleIds)('%s: the announced errors and types, nothing else', async (id) => {
    const example = examples.find(e => e.id === id)!;
    const lines = example.code.split('\n');
    const diagnostics = await worker.check(example.code);

    const expected: Array<{ line: number; parts: string[] }> = [];
    const hints: Array<{ line: number; name: string; type: string }> = [];
    lines.forEach((text, i) => {
      const err = /^\s*\/\/ ✗ (.*)$/.exec(text);
      const hint = /^\s*\/\/ → (.*)$/.exec(text);
      // The code line the comment is about: the nearest line above that is
      // not itself an announcement.
      let above = i - 1;
      while (above >= 0 && /^\s*\/\/ [✗→] /.test(lines[above])) above--;
      if (err) expected.push({ line: above + 1, parts: err[1].split('…').map(p => p.trim()).filter(Boolean) });
      if (hint) {
        const name = /^\s*(?:export\s+)?(?:const|let)\s+([\w$]+)/.exec(lines[above]);
        if (name) hints.push({ line: above + 1, name: name[1], type: hint[1].trim() });
      }
    });

    const errors = diagnostics.filter(d => d.severity === 1);
    for (const want of expected) {
      const hit = errors.find(d => d.line === want.line && containsInOrder(d.message, want.parts));
      if (!hit) throw new Error(`${id}: no diagnostic on line ${want.line} with "${want.parts.join(' … ')}". Got:\n${format(diagnostics)}`);
    }
    const unexpected = errors.filter(d => !expected.some(w => w.line === d.line && containsInOrder(d.message, w.parts)));
    if (unexpected.length > 0) throw new Error(`${id}: unexpected errors:\n${format(unexpected)}`);

    for (const hint of hints) {
      const at = lines[hint.line - 1].indexOf(hint.name);
      const hover = await worker.hover(hint.line, at + 1);
      expect(normalize(hover ?? '')).toContain(normalize(`${hint.name} :: ${hint.type}`));
    }
  });
});

describe('playground editing', () => {
  it('rechecks after an edit, and a fix clears the error', async () => {
    const broken = '// add :: (Number, Number) -> Number\nconst add = (a, b) => a + b;\n\nconst total = add (1, "2");\n';
    const first = await worker.check(broken);
    expect(first.some(d => d.line === 4 && d.severity === 1)).toBe(true);
    const fixed = await worker.check(broken.replace('"2"', '2'));
    expect(fixed.filter(d => d.severity === 1)).toEqual([]);
  });

  it('answers completion after a dot', async () => {
    const text = '// Customer :: { name :: String, email :: String }\n\n// label :: Customer -> String\nconst label = c => c.\n';
    await worker.check(text);
    const result = await worker.request('textDocument/completion', {
      textDocument: { uri: 'file:///playground/main.js' }, position: { line: 3, character: 21 },
      context: { triggerKind: 2, triggerCharacter: '.' },
    });
    const items: Array<{ label: string }> = Array.isArray(result) ? result : result?.items ?? [];
    expect(items.map(i => i.label)).toEqual(expect.arrayContaining(['name', 'email']));
  });
});

function containsInOrder(message: string, parts: string[]): boolean {
  let from = 0;
  for (const part of parts) {
    const at = message.indexOf(part, from);
    if (at < 0) return false;
    from = at + part.length;
  }
  return true;
}

const normalize = (s: string): string => s.replace(/```\w*/g, '').replace(/\s+/g, ' ').trim();
const format = (ds: Array<{ line: number; code: unknown; message: string }>): string =>
  ds.map(d => `  line ${d.line} [${String(d.code)}] ${d.message}`).join('\n');
