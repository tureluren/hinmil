// The playground's examples come from the landing page (site/index.html),
// where tests/site/landingPageExamples.test.ts already checks every one of
// them, and from playground/examples/*.js (checked by
// tests/site/playground.test.ts).  One source, so the website and the
// playground never disagree.

import * as fs from 'fs';
import * as path from 'path';

export interface PlaygroundExample {
  /** Short id, used in the page's URL (`#example=objects`). */
  id: string;
  /** The name in the example menu. */
  title: string;
  /** One sentence above the editor. */
  description: string;
  code: string;
}

/** Project declarations a landing-page sample assumes without showing them. */
const PRELUDES: Record<string, string> = {
  functor: '// ::constraint Functor f { f :: { map :: f a ~> (a -> b) -> f b } }\n\n',
};

const unescape = (s: string): string => s
  .replace(/<[^>]+>/g, '')
  .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#x27;/g, "'").replace(/&amp;/g, '&');

const ROOT = path.resolve(__dirname, '..');

/** The examples of the landing page: the hero first, then the tabs in order. */
export function landingPageExamples(html: string = fs.readFileSync(path.join(ROOT, 'site', 'index.html'), 'utf8')): PlaygroundExample[] {
  const out: PlaygroundExample[] = [];
  const titles = new Map<string, string>();
  for (const m of html.matchAll(/data-ex="ex-(\w+)"[^>]*>([^<]+)<\/button>/g)) titles.set(m[1], unescape(m[2]));

  const hero = /<pre class="code hero-code"([^>]*)><code>([\s\S]*?)<\/code><\/pre>/.exec(html);
  if (hero) {
    const attr = (name: string): string | undefined => {
      const a = new RegExp(`${name}="([^"]*)"`).exec(hero[1]);
      return a ? unescape(a[1]) : undefined;
    };
    const prelude = attr('data-prelude');
    // The page shows the hero's error as a squiggle; here it gets the usual
    // "// ✗" line under the code, like the other examples.
    const errorText = attr('data-error-text');
    const lines = unescape(hero[2]).split('\n');
    const at = errorText ? lines.findIndex(l => l.includes(errorText)) : -1;
    if (at >= 0) lines.splice(at + 1, 0, `// ✗ ${attr('data-error')}`);
    out.push({
      id: 'start',
      title: 'Start: prices with VAT',
      description: 'One signature per function; hover over any name to see its type. The last line passes a text where a number belongs.',
      code: (prelude ? PRELUDES[prelude] ?? '' : '') + lines.join('\n') + '\n',
    });
  }

  for (const m of html.matchAll(/<div class="ex-panel" id="ex-(\w+)"[^>]*>([\s\S]*?)<\/div>/g)) {
    const id = m[1];
    const body = m[2];
    const description = /<p>([\s\S]*?)<\/p>/.exec(body);
    const codes = [...body.matchAll(/<pre class="code"([^>]*)><code>([\s\S]*?)<\/code><\/pre>/g)];
    if (codes.length === 0) continue;
    const prelude = codes.map(c => /data-prelude="(\w+)"/.exec(c[1])).find(Boolean);
    out.push({
      id,
      title: titles.get(id) ?? id,
      description: description ? unescape(description[1]).replace(/\s+/g, ' ').trim() : '',
      code: (prelude ? PRELUDES[prelude[1]] ?? '' : '') + codes.map(c => unescape(c[2])).join('\n\n') + '\n',
    });
  }
  return out;
}

/** The playground's own examples: playground/examples/<id>.js, with a
 *  header of `// @title …` and `// @description …` lines. */
export function ownExamples(dir: string = path.join(ROOT, 'playground', 'examples')): PlaygroundExample[] {
  if (!fs.existsSync(dir)) return [];
  return fs.readdirSync(dir).filter(f => f.endsWith('.js')).sort().map(file => {
    const text = fs.readFileSync(path.join(dir, file), 'utf8');
    const lines = text.split('\n');
    const meta: Record<string, string> = {};
    while (lines.length > 0 && /^\/\/ @\w+ /.test(lines[0])) {
      const [, key, value] = /^\/\/ @(\w+) (.*)$/.exec(lines.shift()!)!;
      meta[key] = value.trim();
    }
    while (lines.length > 0 && lines[0].trim() === '') lines.shift();
    const id = file.replace(/^\d+-/, '').replace(/\.js$/, '');
    return { id, title: meta.title ?? id, description: meta.description ?? '', code: lines.join('\n') };
  });
}

export function allExamples(): PlaygroundExample[] {
  return [...landingPageExamples(), ...ownExamples()];
}
