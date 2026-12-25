// ============================================================================
// The command-line checker: options, output formats and exit statuses.
// Exit status contract (README "Command-Line Checker"): 0 without error
// diagnostics, 1 with errors, 2 for argument, configuration and input failures.
// ============================================================================

import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import { runCli } from '../../src/cli';

const pkg = require('../../package.json') as { version: string };

let root: string;

beforeEach(() => {
  root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'hinmil-cli-options-')));
});

afterEach(() => {
  fs.rmSync(root, { recursive: true, force: true });
});

const write = (relativePath: string, source: string): string => {
  const filePath = path.join(root, relativePath);
  fs.mkdirSync(path.dirname(filePath), { recursive: true });
  fs.writeFileSync(filePath, source);
  return filePath;
};

const invoke = (args: string[], cwd = root) => {
  let stdout = '';
  let stderr = '';
  const code = runCli(args, {
    cwd,
    stdout: (text) => { stdout += text; },
    stderr: (text) => { stderr += text; },
  });
  return { code, stdout, stderr };
};

const INVOICE_WITH_ERROR = [
  '// lineTotal :: { quantity :: Number, unitPrice :: Number } -> Number',
  'const lineTotal = (line) => line.quantity * line.unitPrice;',
  '',
  '// firstLine :: Number',
  'const firstLine = lineTotal ({ quantity: "2", unitPrice: 1250 });',
  '',
].join('\n');

const QUIET = JSON.stringify({ settings: { diagnostics: { missingSignatures: 'off' } } });

describe('information options', () => {
  test.each([['--help'], ['-h']])('%s prints the usage and checks nothing', (flag) => {
    write('invoice.js', INVOICE_WITH_ERROR);
    const result = invoke([flag]);
    expect(result.code).toBe(0);
    expect(result.stdout).toMatch(/^Usage: hinmil \[paths\.\.\.\] \[options\]/);
    expect(result.stdout).toContain('--format <stylish|compact|json>');
    expect(result.stdout).not.toMatch(/HM\d{4}/);
  });

  test.each([['--version'], ['-v']])('%s prints the package version', (flag) => {
    const result = invoke([flag]);
    expect(result.code).toBe(0);
    expect(result.stdout).toBe(`${pkg.version}\n`);
  });
});

describe('JSON output', () => {
  test('lists each diagnostic with absolute file, severity name, numeric code and zero-based range', () => {
    write('hinmil.config.json', QUIET);
    const file = write('invoice.js', INVOICE_WITH_ERROR);
    const result = invoke(['--format', 'json']);
    const output = JSON.parse(result.stdout);

    expect(result.code).toBe(1);
    expect(output.project).toBe(root);
    expect(output.checkedFiles).toEqual([file]);
    expect(output.warnings).toEqual([]);
    expect(output.diagnostics.length).toBeGreaterThan(0);
    const [first] = output.diagnostics;
    expect(first).toEqual({
      file,
      severity: 'error',
      code: 1001,
      message: expect.stringMatching(/String.*Number|Number.*String/),
      range: { start: { line: 4, character: expect.any(Number) }, end: { line: 4, character: expect.any(Number) } },
    });
  });

  test('names non-error severities and still exits with zero', () => {
    write('hinmil.config.json', JSON.stringify({ settings: { diagnostics: { missingSignatures: 'hint' } } }));
    write('money.js', 'const centsToEuros = (cents) => cents / 100;\nmodule.exports = { centsToEuros };\n');
    const result = invoke(['--format', 'json']);
    const output = JSON.parse(result.stdout);
    expect(result.code).toBe(0);
    expect(output.diagnostics.map((d: { severity: string; code: number }) => [d.severity, d.code]))
      .toEqual([['hint', 6001]]);
  });

  test('carries configuration warnings in the result instead of stderr', () => {
    write('hinmil.config.json', JSON.stringify({ settings: { diagnostics: { typeErrors: 'loud', missingSignatures: 'off' } } }));
    write('invoice.js', '// vatRate :: Number\nconst vatRate = 0.21;\n');
    const result = invoke(['--format', 'json']);
    const output = JSON.parse(result.stdout);
    expect(result.code).toBe(0);
    expect(output.warnings.join('\n')).toMatch(/typeErrors/);
    expect(result.stderr).toBe('');
  });
});

describe('stylish output', () => {
  test('prints one-based positions and a summary line', () => {
    write('hinmil.config.json', QUIET);
    write('invoice.js', INVOICE_WITH_ERROR);
    const result = invoke([]);
    expect(result.code).toBe(1);
    expect(result.stdout).toMatch(/^invoice\.js:5:\d+ error HM1001$/m);
    expect(result.stdout).toMatch(/^1 problem \(1 error\) in 1 of 1 file$/m);
  });

  test('shows the source line with a marker below the place of the problem', () => {
    write('hinmil.config.json', QUIET);
    write('invoice.js', INVOICE_WITH_ERROR);
    const lines = invoke([]).stdout.split('\n');
    const source = lines.findIndex(line => line.startsWith('  5 | const firstLine'));
    expect(source).toBeGreaterThan(0);
    expect(lines[source].slice(lines[source + 1].indexOf('^'))).toMatch(/^\{ quantity: "2"|^"2"|^lineTotal/);
    expect(invoke(['--no-frame']).stdout).not.toContain('5 | const');
  });

  test('a long line is cut around the problem, and the marker stays below it', () => {
    write('hinmil.config.json', QUIET);
    write('long.js', `// total :: Number\nconst note = "${'x'.repeat(300)}"; const total = 1; total.trim ();\n`);
    const lines = invoke([]).stdout.split('\n');
    const source = lines.findIndex(line => line.startsWith('  2 | …'));
    expect(lines[source].length).toBeLessThan(140);
    expect(lines[source].slice(lines[source + 1].indexOf('^'))).toMatch(/^(total\.)?trim/);
  });

  test('a clean project reports zero problems', () => {
    write('hinmil.config.json', QUIET);
    write('invoice.js', '// vatRate :: Number\nconst vatRate = 0.21;\n');
    const result = invoke([]);
    expect(result.code).toBe(0);
    expect(result.stdout).toBe('0 problems in 1 file\n');
  });

  test('prints configuration warnings on stderr', () => {
    write('hinmil.config.json', JSON.stringify({ settings: { diagnostics: { typeErrors: 'loud', missingSignatures: 'off' } } }));
    write('invoice.js', '// vatRate :: Number\nconst vatRate = 0.21;\n');
    const result = invoke([]);
    expect(result.code).toBe(0);
    expect(result.stderr).toMatch(/typeErrors/);
  });
});

describe('choosing what is reported', () => {
  const TWO_KINDS = `${INVOICE_WITH_ERROR}const unsigned = (cents) => cents / 100;\n`;
  const codes = (args: string[]) => {
    const result = invoke([...args, '--format', 'json']);
    return { code: result.code, codes: JSON.parse(result.stdout).diagnostics.map((d: { code: number }) => d.code) };
  };

  beforeEach(() => { write('invoice.js', TWO_KINDS); });

  test('--quiet leaves out everything but errors', () => {
    expect(codes([]).codes).toEqual([1001, 6001]);
    expect(codes(['--quiet'])).toEqual({ code: 1, codes: [1001] });
  });

  test('--code and --ignore-code filter, also the exit status', () => {
    expect(codes(['--code', '6001'])).toEqual({ code: 0, codes: [6001] });
    expect(codes(['--ignore-code=HM1001,2004'])).toEqual({ code: 0, codes: [6001] });
  });

  test('--level wins from the project configuration', () => {
    write('hinmil.config.json', QUIET);
    expect(codes([]).codes).toEqual([1001]);
    expect(codes(['--level', 'missingSignatures=error', '--level=typeErrors=off'])).toEqual({ code: 1, codes: [6001] });
  });

  test('--max-warnings fails above the limit, also with --quiet', () => {
    const args = ['--ignore-code', '1001', '--level', 'missingSignatures=warning'];
    expect(invoke([...args, '--max-warnings', '1']).code).toBe(0);
    const result = invoke([...args, '--max-warnings', '0', '--quiet']);
    expect(result.code).toBe(1);
    expect(result.stderr).toMatch(/1 warnings?, more than --max-warnings 0/);
  });
});

describe('choosing how it is shown', () => {
  beforeEach(() => {
    write('hinmil.config.json', QUIET);
    write('invoice.js', INVOICE_WITH_ERROR);
  });

  test('--format compact prints one line per problem', () => {
    const lines = invoke(['--format', 'compact']).stdout.trimEnd().split('\n');
    expect(lines).toHaveLength(2);
    expect(lines[0]).toMatch(/^invoice\.js:5:\d+ error HM1001 \S/);
  });

  test('--summary counts per code and per file', () => {
    const { stdout } = invoke(['--summary']);
    expect(stdout).toMatch(/^By code\n {2}1 {2}HM1001 {2}Type mismatch/);
    expect(stdout).toMatch(/^By file\n {2}1 {2}invoice\.js$/m);
    expect(stdout).not.toContain('5 |');
  });

  test('colour only on request or in a terminal', () => {
    expect(invoke([]).stdout).not.toContain('\u001b[');
    expect(invoke(['--color']).stdout).toContain('\u001b[31merror');
    let stdout = '';
    runCli(['--no-color'], { cwd: root, color: true, stdout: (text) => { stdout += text; }, stderr: () => {} });
    expect(stdout).not.toContain('\u001b[');
  });
});

describe('project and configuration options', () => {
  test('--project checks another directory, relative to the working directory', () => {
    write('shop/hinmil.config.json', QUIET);
    write('shop/invoice.js', INVOICE_WITH_ERROR);
    const result = invoke(['--project', 'shop', '--format', 'json']);
    expect(result.code).toBe(1);
    expect(JSON.parse(result.stdout).project).toBe(path.join(root, 'shop'));
  });

  test('--config with a JSON-compatible JavaScript file applies its settings', () => {
    write('ci/hinmil.strict.js', `module.exports = ${JSON.stringify({ settings: { diagnostics: { typeErrors: 'warning', missingSignatures: 'off' } } })};\n`);
    write('invoice.js', INVOICE_WITH_ERROR);
    const result = invoke(['--config', 'ci/hinmil.strict.js', '--format', 'json']);
    const output = JSON.parse(result.stdout);
    expect(result.code).toBe(0);
    expect(output.diagnostics.every((d: { severity: string }) => d.severity === 'warning')).toBe(true);
  });

  test('--config applies to every file, also below a folder with its own configuration', () => {
    write('ci/hinmil.json', QUIET);
    write('server/hinmil.config.json', JSON.stringify({ settings: { diagnostics: { missingSignatures: 'error' } } }));
    write('server/money.js', 'const centsToEuros = (cents) => cents / 100;\nmodule.exports = { centsToEuros };\n');
    const result = invoke(['--config', 'ci/hinmil.json', '--format', 'json']);
    expect(result.code).toBe(0);
    expect(JSON.parse(result.stdout).diagnostics).toEqual([]);
  });

  test('without --config a nested configuration governs its own folder', () => {
    write('hinmil.config.json', QUIET);
    write('server/hinmil.config.json', JSON.stringify({ settings: { diagnostics: { missingSignatures: 'error' } } }));
    write('server/money.js', 'const centsToEuros = (cents) => cents / 100;\nmodule.exports = { centsToEuros };\n');
    write('client/format.js', 'const euros = (cents) => cents / 100;\nmodule.exports = { euros };\n');
    const result = invoke(['--format', 'json']);
    const output = JSON.parse(result.stdout);
    expect(result.code).toBe(1);
    expect(output.diagnostics.map((d: { file: string; code: number }) => [path.relative(root, d.file), d.code]))
      .toEqual([['server/money.js', 6001]]);
  });
});

describe('exit status 2: the check could not run', () => {
  const fails = (args: string[], message: RegExp) => {
    const result = invoke(args);
    expect(result.code).toBe(2);
    expect(result.stdout).toBe('');
    expect(result.stderr).toMatch(/^hinmil: /);
    expect(result.stderr).toMatch(message);
  };

  test('an unknown option', () => fails(['--strict'], /Unknown option: --strict/));
  test('an unsupported output format', () => fails(['--format', 'xml'], /--format must be 'stylish', 'compact' or 'json'/));
  test('--project without a directory', () => fails(['--project'], /--project requires a directory/));
  test('--config without a file', () => fails(['--config'], /--config requires a file/));
  test('--ext without an extension', () => fails(['--ext'], /--ext requires an extension/));

  test('an unknown code', () => fails(['--code', '1234'], /--code: unknown code '1234'/));
  test('--max-warnings without a number', () => fails(['--max-warnings', 'none'], /--max-warnings requires a number/));
  test('an unknown diagnostic', () => fails(['--level', 'typos=error'], /--level: unknown diagnostic 'typos' \(expected one of typeErrors/));
  test('an unknown level', () => fails(['--level', 'typeErrors=loud'], /--level: 'typeErrors' needs one of off/));

  test('a project root that is a file', () => {
    write('invoice.js', INVOICE_WITH_ERROR);
    fails(['--project', 'invoice.js'], /Project root is not a directory/);
  });

  test('a project root that does not exist', () => fails(['--project', 'missing'], /ENOENT|no such file/));

  test('an input path that does not exist', () => {
    write('invoice.js', INVOICE_WITH_ERROR);
    fails(['src/invoice.js'], /Input does not exist or is unreadable/);
  });

  test('an explicit configuration file that does not exist', () => {
    fails(['--config', 'hinmil.ci.json'], /Cannot read config/);
  });

  test('a JavaScript configuration that is not a plain object export', () => {
    write('hinmil.config.js', 'const base = require ("./base");\nmodule.exports = Object.assign ({}, base);\n');
    fails(['--config', 'hinmil.config.js'], /Invalid config .*JSON-compatible module\.exports object/);
  });

  test('a configuration file of an unsupported type', () => {
    write('hinmil.yaml', 'settings:\n  diagnostics: {}\n');
    fails(['--config', 'hinmil.yaml'], /Invalid config .*expected a \.json or \.js file/);
  });
});
