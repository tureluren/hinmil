// Every code sample on the landing page (site/index.html) is checked here,
// so the page never shows something HinMil does not do.
//
// Conventions in a sample:
//   // → T          on its own line: the binding on the line above has type T
//                   (checked by turning it into an annotation `// name :: T`)
//   // ✗ message    the line above gets a diagnostic containing `message`;
//                   "…" in the message skips text (parts must appear in order)
// Every other diagnostic fails the test.  A sample with data-prelude="name"
// is checked with that (unshown) project declaration in front of it.  A sample
// with data-error-text="code" data-error="message" (the hero, which shows the
// error as a squiggle) expects that message on the line holding that code.

import * as fs from 'fs';
import * as path from 'path';
import { inferSource } from '../helpers/infer';
import { classifyDiagnosticCode } from '../../src/services/diagnosticCodes';

const PRELUDES: Record<string, string> = {
  functor: '// ::constraint Functor f { f :: { map :: f a ~> (a -> b) -> f b } }\n',
};

const html = fs.readFileSync(path.resolve(__dirname, '..', '..', 'site', 'index.html'), 'utf8');

const unescape = (s: string): string => s
  .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#x27;/g, "'").replace(/&amp;/g, '&');

interface Sample { name: string; code: string; prelude: string; errorText?: string; error?: string }

const samples: Sample[] = [];
for (const m of html.matchAll(/<pre class="code(?: hero-code)?"([^>]*)><code>([\s\S]*?)<\/code><\/pre>/g)) {
  const attr = (name: string): string | undefined => {
    const a = new RegExp(`${name}="([^"]*)"`).exec(m[1]);
    return a ? unescape(a[1]) : undefined;
  };
  const code = unescape(m[2]);
  const before = html.slice(0, m.index);
  const panel = /id="ex-(\w+)"/.exec(before.slice(before.lastIndexOf('id="ex-')));
  const name = m[0].includes('hero-code') ? 'hero'
    : before.includes('id="start"') ? 'get started'
    : panel ? `example ${panel[1]}` : `sample ${samples.length}`;
  const prelude = attr('data-prelude');
  samples.push({ name, code, prelude: prelude ? PRELUDES[prelude] : '', errorText: attr('data-error-text'), error: attr('data-error') });
}

interface Expectation { line: number; parts: string[] }

function prepare(sample: Sample): { source: string; errors: Expectation[] } {
  const out: string[] = sample.prelude ? sample.prelude.replace(/\n$/, '').split('\n') : [];
  const errors: Expectation[] = [];
  for (const line of sample.code.split('\n')) {
    const hint = /^\s*\/\/ → (.*)$/.exec(line);
    const err = /^\s*\/\/ ✗ (.*)$/.exec(line);
    if (hint) {
      const binding = out.pop() ?? '';
      const name = /^const (\w+)/.exec(binding);
      if (!name) throw new Error(`${sample.name}: "→" must follow a const binding, got: ${binding}`);
      out.push(`// ${name[1]} :: ${hint[1]}`, binding);
    } else if (err) {
      errors.push({ line: out.length, parts: err[1].split('…').map(p => p.trim()).filter(Boolean) });
    } else {
      out.push(line);
    }
  }
  if (sample.errorText) {
    const at = out.findIndex(l => l.includes(sample.errorText!));
    if (at < 0) throw new Error(`${sample.name}: data-error-text not found in the code`);
    errors.push({ line: at + 1, parts: [sample.error ?? ''] });
  }
  return { source: out.join('\n'), errors };
}

describe('landing page code samples', () => {
  it('finds the samples', () => {
    expect(samples.length).toBeGreaterThanOrEqual(12);
    expect(samples.map(s => s.name)).toContain('hero');
  });

  it('shows the hero error in its hover card, with its code', () => {
    const hero = samples.find(s => s.name === 'hero')!;
    const caption = /<figcaption class="hover-err"><span class="hover-code">HM(\d+)<\/span>([^<]*)<\/figcaption>/.exec(html);
    expect(caption).not.toBeNull();
    expect(unescape(caption![2])).toBe(hero.error);
    expect(Number(caption![1])).toBe(classifyDiagnosticCode(hero.error!));
  });

  it.each(samples.map(s => [s.name, s] as const))('%s', (_name, sample) => {
    const { source, errors } = prepare(sample);
    const got = inferSource(source).diagnostics.map(d => ({
      line: source.slice(0, d.start).split('\n').length,
      message: d.message,
    }));
    const matches = (e: Expectation, g: { line: number; message: string }): boolean => {
      if (g.line !== e.line) return false;
      let from = 0;
      for (const part of e.parts) {
        const at = g.message.indexOf(part, from);
        if (at < 0) return false;
        from = at + part.length;
      }
      return true;
    };
    const missing = errors.filter(e => !got.some(g => matches(e, g)));
    const unexpected = got.filter(g => !errors.some(e => e.line === g.line));
    expect({ missing, unexpected }).toEqual({ missing: [], unexpected: [] });
  });
});
