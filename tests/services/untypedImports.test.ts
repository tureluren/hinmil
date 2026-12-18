// `hinmil.diagnostics.untypedImports`: an import from a package without HM
// types is `Any`, and this optional diagnostic shows where that happens.
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import { DiagnosticSeverity } from 'vscode-languageserver/node';
import { ProjectChecker } from '../../src/services/projectChecker';
import { HM_UNTYPED_IMPORT, classifyDiagnosticCode } from '../../src/services/diagnosticCodes';

describe('untypedImports', () => {
  let root: string;

  beforeEach(() => {
    root = fs.mkdtempSync(path.join(os.tmpdir(), 'hinmil-untyped-'));
    pkg('slugger', 'exports.slugify = s => s.toLowerCase ();\n');
  });
  afterEach(() => { fs.rmSync(root, { recursive: true, force: true }); });

  const write = (rel: string, source: string): string => {
    const file = path.join(root, rel);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, source);
    return file;
  };
  const pkg = (name: string, source: string, extra: object = {}): void => {
    write(`node_modules/${name}/package.json`, JSON.stringify({ name, version: '1.0.0', main: 'index.js', ...extra }));
    write(`node_modules/${name}/index.js`, source);
  };
  const check = (source: string, level: string | null = 'warning', config: object = {}) => {
    write('hinmil.config.json', JSON.stringify({
      ...config,
      settings: { diagnostics: { missingSignatures: 'off', ...(level ? { untypedImports: level } : {}) } },
    }));
    const file = write('src/main.js', source);
    return new ProjectChecker(root).checkFile(file).diagnostics;
  };
  const untyped = (...args: Parameters<typeof check>) =>
    check(...args).filter((d) => d.code === HM_UNTYPED_IMPORT);

  const SLUGGER = 'import { slugify } from "slugger";\n\nexport const slug = slugify ("Hello World");\n';

  test('is off by default', () => {
    expect(check(SLUGGER, null)).toEqual([]);
  });

  test('reports the package name, with the file to add types in', () => {
    const [d, ...rest] = untyped(SLUGGER);
    expect(rest).toEqual([]);
    expect(d.severity).toBe(DiagnosticSeverity.Warning);
    expect(d.range).toEqual({ start: { line: 0, character: 24 }, end: { line: 0, character: 33 } });
    expect(d.message).toBe(
      "No HinMil types for 'slugger': everything imported from it is Any and is not checked. Add types in hm-types/slugger.hm",
    );
    expect(classifyDiagnosticCode(d.message)).toBe(HM_UNTYPED_IMPORT);
  });

  test('follows the configured level', () => {
    expect(untyped(SLUGGER, 'error')[0].severity).toBe(DiagnosticSeverity.Error);
    expect(untyped(SLUGGER, 'off')).toEqual([]);
  });

  test('the suggested file makes the warning go away, and the import is checked', () => {
    write('hm-types/slugger.hm', 'slugify :: String -> String\n');
    const diagnostics = check('import { slugify } from "slugger";\n\nexport const slug = slugify (42);\n');
    expect(diagnostics.map((d) => d.code)).toEqual([1001]);
  });

  test('names the configured types folder, and the file of a subpath', () => {
    write('node_modules/slugger/fp.js', 'exports.slugify = s => s;\n');
    const [d] = untyped('import { slugify } from "slugger/fp";\nslugify ("a");\n', 'warning', { typesDir: 'types' });
    expect(d.message).toContain('Add types in types/slugger/fp.hm');
    write('types/slugger/fp.hm', 'slugify :: String -> String\n');
    expect(untyped('import { slugify } from "slugger/fp";\nslugify ("a");\n', 'warning', { typesDir: 'types' })).toEqual([]);
  });

  test('covers every form that binds names, once per package', () => {
    const forms = [
      'import slugger from "slugger";\n',
      'import * as slugger from "slugger";\n',
      'import slugger, { slugify } from "slugger";\n',
      'export { slugify } from "slugger";\n',
      'export * from "slugger";\n',
      'const slugger = require ("slugger");\n',
      'const { slugify } = require ("slugger");\n',
      'const slug = require ("slugger").slugify ("a");\n',
    ];
    for (const source of forms) {
      expect({ source, count: untyped(source).length }).toEqual({ source, count: 1 });
    }
    const twice = untyped('import { slugify } from "slugger";\nimport slugger from "slugger";\n');
    expect(twice.map((d) => d.range.start.line)).toEqual([0]);
  });

  test('scoped packages', () => {
    pkg('@acme/money', 'exports.format = n => String (n);\n');
    expect(untyped('import { format } from "@acme/money";\nformat (1);\n')[0].message).toContain('hm-types/@acme/money.hm');
  });

  test('leaves typed packages, own files, assets and side-effect imports alone', () => {
    pkg('typed', 'exports.twice = n => n * 2;\n', { hinmil: { sidecars: 'index.hm' } });
    write('node_modules/typed/index.hm', 'twice :: Number -> Number\n');
    write('node_modules/slugger/theme.css', 'a {}\n');
    write('src/own.js', 'export const own = x => x;\n');
    write('src/logo.svg', '<svg/>\n');
    expect(untyped([
      'import { twice } from "typed";',
      'import { readFileSync } from "fs";',
      'import { own } from "./own";',
      'import logo from "./logo.svg";',
      'import theme from "slugger/theme.css";',
      'import "slugger";',
      'export const all = [own (twice (1)), readFileSync, logo, theme];',
      '',
    ].join('\n'))).toEqual([]);
  });

  test('respects ::ignore on the line above', () => {
    expect(untyped(`// ::ignore\n${SLUGGER}`)).toEqual([]);
  });

  test('an unresolved package keeps its own error only', () => {
    const codes = check('import { x } from "not-installed";\nx;\n').map((d) => d.code);
    expect(codes).toContain(3003);
    expect(codes).not.toContain(HM_UNTYPED_IMPORT);
  });
});
