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
import { workspaceFiles } from '../../playground/workspaceFiles';
import { ownExamples } from '../../playground/examples';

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
// The playground's own examples (playground/examples/*.js) come after them.
const ownIds = ownExamples().map(e => e.id);

describe('playground build', () => {
  it('bundles no Node built-ins', () => {
    const bundle = fs.readFileSync(path.join(outDir, 'worker.js'), 'utf8');
    expect(bundle).not.toMatch(/require\(["'](fs|path|url|child_process|os)["']\)/);
  });

  it('offers the landing-page examples, hero first, then its own', () => {
    expect(ownIds).toContain('constraints');
    expect(examples.map(e => e.id)).toEqual([...exampleIds, ...ownIds]);
    for (const e of examples) {
      expect(e.title).not.toBe('');
      expect(e.description).not.toBe('');
    }
  });
});

describe('playground examples', () => {
  it.each([...exampleIds, ...ownIds])('%s: the announced errors and types, nothing else', async (id) => {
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

describe('examples loaded from elsewhere (#load=…)', () => {
  // The page posts the loaded files before the server starts; a library's
  // package with its HM sidecars then types the example, as after an install.
  // The neutral query-builder fixture stands in for such a library.
  const FIXTURE = path.join(__dirname, '..', 'fixtures', 'scenarios', 'query-builder', '_node_modules');
  const packageFiles = (): Record<string, string> => {
    const files: Record<string, string> = {};
    const walk = (dir: string, rel: string): void => {
      for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
        const from = path.join(dir, entry.name);
        if (entry.isDirectory()) walk(from, `${rel}${entry.name}/`);
        else if (!entry.name.endsWith('.js')) files[`${rel}${entry.name}`] = fs.readFileSync(from, 'utf8');
      }
    };
    walk(FIXTURE, 'node_modules/');
    return files;
  };

  let loadedWorker: PlaygroundWorker;
  beforeAll(async () => {
    loadedWorker = new PlaygroundWorker(path.join(outDir, 'worker.js'));
    await loadedWorker.start({
      ...packageFiles(),
    });
  }, 30_000);
  afterAll(() => loadedWorker?.dispose());

  it('types the example with the package\'s sidecars, without its JavaScript', async () => {
    const code = `import SqlKit from "sqlkit";

const { tables } = SqlKit ({ querier: (_q, _v) => Promise.resolve ([]) });
const { Departments } = tables.core;

const readAll = Departments (["id", "name"]);

// names :: () -> Promise Error [String]
const names = () => readAll ().then (rows => rows.map (row => row.name));

// codes :: () -> Promise Error [String]
const codes = () => readAll ().then (rows => rows.map (row => row.code));
`;
    const errors = (await loadedWorker.check(code)).filter(d => d.severity === 1);
    expect(errors.map(d => `${d.line} ${d.message}`)).toEqual([
      expect.stringMatching(/^12 Property 'code' does not exist on type '\{ id :: Number, name :: String \}'/),
    ]);
    expect(normalize(await loadedWorker.hover(6, 7) ?? '')).toContain('-> Promise e [{ id :: Number, name :: String }]');
  });

  it('keeps the files inside the workspace', () => {
    expect(workspaceFiles({
      'node_modules/kit/package.json': '{}',
      './node_modules/kit/kit.hm': 'Kit :: Number',
      '../escape.hm': 'x',
      'node_modules/../../escape.hm': 'x',
      '/hinmil/hm-types-builtin/react.hm': 'x',
      'node_modules/kit/number.hm': 42,
    })).toEqual({
      '/playground/node_modules/kit/package.json': '{}',
      '/playground/node_modules/kit/kit.hm': 'Kit :: Number',
    });
    expect(workspaceFiles(null)).toEqual({});
  });

  it('a worker without loaded files does not know the package', async () => {
    const errors = (await worker.check('import SqlKit from "sqlkit";\n')).filter(d => d.severity === 1);
    expect(errors.map(d => d.message).join('\n')).toMatch(/sqlkit/);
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
