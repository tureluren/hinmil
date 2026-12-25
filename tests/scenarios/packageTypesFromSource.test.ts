// ============================================================================
// A package that keeps its signatures in its JavaScript needs no `.hm` copy of
// them: its entry module re-exports, its `package.json` also names a
// TypeScript declaration file, and the types its modules share are in a
// `hinmil.globals` file.
// ============================================================================

import { runCli } from '../../src/cli';
import { TempProject } from '../helpers/project';

describe('the types of a package come from its own source', () => {
  const project = new TempProject('package-types-from-source');

  beforeAll(() => {
    project.setup();
    const pkg = 'node_modules/ui-kit/';
    project.write(`${pkg}package.json`, JSON.stringify({
      name: 'ui-kit', type: 'module', main: './build/index.js',
      exports: { '.': { types: './build/index.d.ts', default: './build/index.js' } },
      hinmil: { globals: ['./build/types.hm'] },
    }));
    project.write(`${pkg}build/index.d.ts`, 'export declare const Icon: unknown;\n');
    project.write(`${pkg}build/index.js`, 'export { Icon } from "./Icon.js";\nexport * from "./Table.js";\n');
    project.write(`${pkg}build/types.hm`, [
      'Intent :: "good" | "bad"',
      'LinkComponent :: { href :: String } -> String',
    ].join('\n'));
    project.write(`${pkg}build/names.js`, '// IconName :: "bell" | "bike"\n\n// ICONS :: [String]\nexport const ICONS = ["bell", "bike"];\n');
    project.write(`${pkg}build/Icon.js`, [
      '// ::types ./names.js',
      '// Icon :: { name :: IconName, intent :: Intent } -> String',
      'export const Icon = ({ name, intent }) => name + intent;',
    ].join('\n'));
    project.write(`${pkg}build/Table.js`, [
      '// Column :: { key :: String, text :: a -> String }',
      '',
      '// Table :: { columns :: [Column a], rows :: [a], link :: LinkComponent } -> String',
      'export const Table = ({ columns, rows, link }) => rows.map(row => columns.map(c => link({ href: c.text(row) })).join()).join();',
    ].join('\n'));
  });
  afterAll(() => project.cleanup());

  const messages = (source: string): string[] =>
    project.inferSource('page.js', source).diagnostics.filter(d => d.severity !== 3).map(d => d.message);

  test('type names behind `export … from` are known and expanded', () => {
    const page = (icon: string): string => `
      import { Icon } from 'ui-kit';
      // iconOf :: Boolean -> IconName
      const iconOf = on => (on ? 'bell' : '${icon}');
      export const label = Icon({ name: iconOf(true), intent: 'good' });`;
    expect(messages(page('bike'))).toEqual([]);
    expect(messages(page('car'))).not.toEqual([]);
  });

  test('a file that only names the types loads them with ::types', () => {
    const page = (intent: string): string => `
      // ::types ui-kit
      // intentOf :: Number -> Intent
      export const intentOf = n => (n > 0 ? 'good' : '${intent}');`;
    expect(messages(page('bad'))).toEqual([]);
    expect(messages(page('ugly'))).not.toEqual([]);
  });

  test('a parametric type and a function type of the package check the props', () => {
    const page = (text: string, link: string): string => `
      import { Table } from 'ui-kit';
      // link :: LinkComponent
      const link = ({ href }) => ${link};
      // columns :: [Column { name :: String }]
      const columns = [{ key: 'name', text: row => ${text} }];
      export const page = Table({ columns, rows: [{ name: 'Ann' }], link });`;
    expect(messages(page('row.name', 'href'))).toEqual([]);
    expect(messages(page('row.name.toFixed(1)', 'href'))).toEqual([expect.stringContaining("'toFixed' does not exist on type String")]);
    expect(messages(page('row.age', 'href'))).toEqual([expect.stringContaining("'age'")]);
    expect(messages(page('row.name', 'href.length'))).not.toEqual([]);
  });

  test('::types in the globals file makes the types known in every file', () => {
    project.write('package.json', '{ "name": "shop" }');
    project.write('hinmil.config.json', '{ "globals": ["./globals.hm"] }');
    project.write('globals.hm', '::types ui-kit\n');
    const check = (intent: string, text: string): string[] => {
      project.write('src/page.js', `
        // intentOf :: Number -> Intent
        export const intentOf = n => (n > 0 ? 'good' : '${intent}');
        // icon :: IconName
        export const icon = 'bell';
        // columns :: [Column { name :: String }]
        export const columns = [{ key: 'name', text: row => ${text} }];`);
      let out = '';
      runCli(['src', '--format', 'compact'], { cwd: project.root, stdout: t => { out += t; }, stderr: () => {} });
      return out.split('\n').filter(line => / error /.test(line));
    };
    expect(check('bad', 'row.name')).toEqual([]);
    expect(check('ugly', 'row.name')).toEqual([expect.stringContaining("'intentOf'")]);
    expect(check('bad', 'row.age')).toEqual([expect.stringContaining("'age'")]);
  });
});
