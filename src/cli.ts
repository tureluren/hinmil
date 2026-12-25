#!/usr/bin/env node

import * as fs from 'fs';
import * as path from 'path';
import { Diagnostic, DiagnosticSeverity } from 'vscode-languageserver/node';
import { DIAGNOSTIC_LEVELS, DiagnosticLevel, HinMilProjectConfig, defaultSettings, findScopeRoot } from './config';
import { ProjectChecker } from './services/projectChecker';
import { loadProjectConfig } from './services/globalsLoader';
import { FileDiagnostic, OutputOptions, formatCompact, formatStylish, formatSummary, formatTotal, severityName } from './cliOutput';
import { describeCode, isDiagnosticCode } from './services/diagnosticCodes';
import { FileSelection, addExtensions, globMatches, isSelectedFile, mergeFileSelection } from './services/fileSelection';

const FORMATS = ['stylish', 'compact', 'json'] as const;
type Format = typeof FORMATS[number];

interface CliOptions {
  projectRoot: string;
  configPath?: string;
  format: Format;
  inputs: string[];
  extensions: string[];
  /** Report only these codes (empty: all of them). */
  codes: number[];
  ignoredCodes: number[];
  /** Diagnostic levels of this run, on top of the project configuration. */
  levels: Record<string, DiagnosticLevel>;
  quiet: boolean;
  maxWarnings?: number;
  summary: boolean;
  frame: boolean;
  /** Undefined: colour when the output is a terminal. */
  color?: boolean;
  help: boolean;
  version: boolean;
}

export interface CliIo {
  cwd: string;
  stdout: (text: string) => void;
  stderr: (text: string) => void;
  /** May the output be coloured?  Default: no. */
  color?: boolean;
  /** Optional editor-compatible layer, primarily for embedded/test use. */
  settingsLayer?: unknown;
}

function usage(): string {
  return [
    'Usage: hinmil [paths...] [options]',
    '',
    'What to check:',
    '  --project <directory>     Project root (default: current directory)',
    '  --config <file>           Explicit hinmil JSON or JS config',
    '  --ext <extension>         Add a file extension (repeatable)',
    '',
    'What to report:',
    '  --quiet                   Errors only',
    '  --code <code,...>         Only these codes, e.g. --code 1001,1005 (repeatable)',
    '  --ignore-code <code,...>  Everything but these codes (repeatable)',
    '  --level <name>=<level>    Level of a diagnostic for this run, e.g.',
    '                            --level missingSignatures=error (repeatable)',
    '  --max-warnings <number>   Fail when there are more warnings than this',
    '',
    'How to show it:',
    '  --format <stylish|compact|json>',
    '                            With the source line (default), one line per',
    '                            problem, or machine-readable',
    '  --summary                 Count per code and per file, without the problems',
    '  --no-frame                Leave the source lines out',
    '  --color, --no-color       Colour, or not (default: only in a terminal)',
    '',
    '  --help, -h                Show this help',
    '  --version, -v             Show the package version',
  ].join('\n');
}

function parseCodes(value: string, option: string): number[] {
  return value.split(',').map(part => {
    const code = Number(part.trim().replace(/^HM/i, ''));
    if (!isDiagnosticCode(code)) throw new Error(`${option}: unknown code '${part.trim()}'`);
    return code;
  });
}

function parseLevel(value: string): [string, DiagnosticLevel] {
  const [name, level] = value.split('=');
  const configurable = Object.entries(defaultSettings.diagnostics)
    .filter(([, fallback]) => DIAGNOSTIC_LEVELS.has(fallback as DiagnosticLevel))
    .map(([key]) => key)
    .filter(key => key !== 'trustAnnotations');
  if (!configurable.includes(name)) {
    throw new Error(`--level: unknown diagnostic '${name}' (expected one of ${configurable.join(', ')})`);
  }
  if (!DIAGNOSTIC_LEVELS.has(level as DiagnosticLevel)) {
    throw new Error(`--level: '${name}' needs one of ${[...DIAGNOSTIC_LEVELS].join(', ')}, e.g. --level ${name}=error`);
  }
  return [name, level as DiagnosticLevel];
}

function parseArguments(args: string[], cwd: string): CliOptions {
  const options: CliOptions = {
    projectRoot: cwd,
    format: 'stylish',
    inputs: [],
    extensions: [],
    codes: [],
    ignoredCodes: [],
    levels: {},
    quiet: false,
    summary: false,
    frame: true,
    help: false,
    version: false,
  };
  const flags: Record<string, () => void> = {
    '--help': () => { options.help = true; },
    '-h': () => { options.help = true; },
    '--version': () => { options.version = true; },
    '-v': () => { options.version = true; },
    '--quiet': () => { options.quiet = true; },
    '--summary': () => { options.summary = true; },
    '--no-frame': () => { options.frame = false; },
    '--color': () => { options.color = true; },
    '--no-color': () => { options.color = false; },
  };
  // Options with a value: what is missing without one, and what to do with it.
  const valued: Record<string, [string, (value: string) => void]> = {
    '--project': ['a directory', value => { options.projectRoot = path.resolve(cwd, value); }],
    '--config': ['a file', value => { options.configPath = path.resolve(cwd, value); }],
    '--ext': ['an extension', value => { options.extensions.push(value); }],
    '--code': ['a code', value => { options.codes.push(...parseCodes(value, '--code')); }],
    '--ignore-code': ['a code', value => { options.ignoredCodes.push(...parseCodes(value, '--ignore-code')); }],
    '--level': ['a <name>=<level>', value => {
      const [name, level] = parseLevel(value);
      options.levels[name] = level;
    }],
    '--max-warnings': ['a number', value => {
      if (!/^\d+$/.test(value)) throw new Error('--max-warnings requires a number');
      options.maxWarnings = Number(value);
    }],
    '--format': ['a format', value => {
      if (!FORMATS.includes(value as Format)) throw new Error("--format must be 'stylish', 'compact' or 'json'");
      options.format = value as Format;
    }],
  };
  for (let index = 0; index < args.length; index++) {
    const argument = args[index];
    const [, name, inline] = /^(--[a-z-]+)=([^]*)$/.exec(argument) ?? [undefined, argument, undefined];
    if (Object.keys(flags).includes(argument)) flags[argument]();
    else if (Object.keys(valued).includes(name)) {
      const [needed, apply] = valued[name];
      const value = inline ?? args[++index];
      if (!value) throw new Error(`${name} requires ${needed}`);
      apply(value);
    } else if (argument.startsWith('-')) {
      throw new Error(`Unknown option: ${argument} (see hinmil --help)`);
    } else {
      options.inputs.push(path.resolve(cwd, argument));
    }
  }
  options.projectRoot = path.resolve(options.projectRoot);
  return options;
}

/** The project configuration with the `--level`s of this run on top. */
function withLevels(config: HinMilProjectConfig, levels: CliOptions['levels']): HinMilProjectConfig {
  if (Object.keys(levels).length === 0) return config;
  return {
    ...config,
    settings: { ...config.settings, diagnostics: { ...config.settings?.diagnostics, ...levels } },
  };
}

/** Does `--quiet`, `--code` or `--ignore-code` leave this diagnostic in? */
function isReported({ severity, code }: Diagnostic, options: CliOptions): boolean {
  if (options.quiet && (severity ?? DiagnosticSeverity.Error) !== DiagnosticSeverity.Error) return false;
  if (options.codes.length > 0 && !options.codes.includes(Number(code))) return false;
  return !options.ignoredCodes.includes(Number(code));
}

function loadExplicitConfig(filePath: string): HinMilProjectConfig {
  let source: string;
  try {
    source = fs.readFileSync(filePath, 'utf8');
  } catch (error) {
    throw new Error(`Cannot read config '${filePath}': ${error instanceof Error ? error.message : String(error)}`);
  }
  try {
    if (filePath.endsWith('.json')) return JSON.parse(source) as HinMilProjectConfig;
    if (filePath.endsWith('.js')) {
      const match = /module\.exports\s*=\s*(\{[^]*\})\s*;?\s*$/.exec(source);
      if (!match) throw new Error('expected a JSON-compatible module.exports object');
      return JSON.parse(match[1]) as HinMilProjectConfig;
    }
    throw new Error('expected a .json or .js file');
  } catch (error) {
    throw new Error(`Invalid config '${filePath}': ${error instanceof Error ? error.message : String(error)}`);
  }
}

function discoverFiles(
  inputs: string[], projectRoot: string,
  selection: FileSelection = mergeFileSelection([]),
): string[] {
  const found = new Set<string>();
  // Real paths of every traversed directory: a symlink cycle (or two links
  // to the same directory) is visited at most once.
  const visitedDirectories = new Set<string>();
  let rootReal: string;
  try { rootReal = fs.realpathSync(projectRoot); } catch { rootReal = path.resolve(projectRoot); }
  const withinRoot = (real: string): boolean =>
    real === rootReal || real.startsWith(rootReal + path.sep);

  const visitDirectory = (target: string): void => {
    let real: string;
    try { real = fs.realpathSync(target); } catch { return; }
    if (visitedDirectories.has(real)) return;
    visitedDirectories.add(real);
    const entries = fs.readdirSync(target, { withFileTypes: true })
      .sort((left, right) => left.name.localeCompare(right.name));
    for (const entry of entries) {
      const child = path.join(target, entry.name);
      let stat: fs.Stats;
      // Broken symlinks and transient entries are skipped, not fatal.
      try { stat = fs.statSync(child); } catch { continue; }
      if (stat.isDirectory()) {
        const relative = path.relative(projectRoot, child).replace(/\\/g, '/');
        if (selection.exclude.some(glob => globMatches(`${relative}/x`, glob))) continue;
        // A symlinked directory must stay inside the project root; links that
        // escape (e.g. into a global store or $HOME) are never traversed.
        if (entry.isSymbolicLink()) {
          let childReal: string;
          try { childReal = fs.realpathSync(child); } catch { continue; }
          if (!withinRoot(childReal)) continue;
        }
        visitDirectory(child);
      } else if (stat.isFile()) {
        if (isSelectedFile(child, projectRoot, selection)) found.add(path.resolve(child));
      }
    }
  };

  for (const input of inputs.length > 0 ? inputs : [projectRoot]) {
    let stat: fs.Stats;
    try {
      stat = fs.statSync(input);
    } catch {
      throw new Error(`Input does not exist or is unreadable: ${input}`);
    }
    if (stat.isFile()) {
      if (isSelectedFile(input, projectRoot, selection)) found.add(path.resolve(input));
    } else if (stat.isDirectory()) {
      visitDirectory(input);
    } else {
      throw new Error(`Input is not a file or directory: ${input}`);
    }
  }
  return [...found].sort();
}

function compareDiagnostics(left: FileDiagnostic, right: FileDiagnostic): number {
  return left.file.localeCompare(right.file)
    || left.diagnostic.range.start.line - right.diagnostic.range.start.line
    || left.diagnostic.range.start.character - right.diagnostic.range.start.character
    || (left.diagnostic.severity ?? DiagnosticSeverity.Error) - (right.diagnostic.severity ?? DiagnosticSeverity.Error)
    || String(left.diagnostic.code ?? '').localeCompare(String(right.diagnostic.code ?? ''))
    || left.diagnostic.message.localeCompare(right.diagnostic.message);
}

function packageVersion(): string {
  // Both the repository build and the published package place this file at
  // <root>/dist/cli.js → ../package.json; the second candidate covers any
  // nested dist layout.
  for (const candidate of ['../package.json', '../../package.json']) {
    try {
      const parsed = JSON.parse(fs.readFileSync(path.resolve(__dirname, candidate), 'utf8')) as { version?: unknown };
      if (typeof parsed.version === 'string') return parsed.version;
    } catch { /* try the next layout */ }
  }
  return 'unknown';
}

export function runCli(args: string[], io: CliIo = {
  cwd: process.cwd(),
  stdout: (text) => process.stdout.write(text),
  stderr: (text) => process.stderr.write(text),
  color: process.stdout.isTTY === true && !process.env.NO_COLOR,
}): number {
  let options: CliOptions;
  try {
    options = parseArguments(args, io.cwd);
    if (options.help) {
      io.stdout(`${usage()}\n`);
      return 0;
    }
    if (options.version) {
      io.stdout(`${packageVersion()}\n`);
      return 0;
    }
    if (!fs.statSync(options.projectRoot).isDirectory()) {
      throw new Error(`Project root is not a directory: ${options.projectRoot}`);
    }
    // Configuration must be known before walking: it determines extensions
    // and include/exclude patterns, including for explicit path arguments.
    const config = options.configPath
      ? loadExplicitConfig(options.configPath)
      : loadProjectConfig(options.projectRoot);
    const warnings: string[] = [];
    const editorFiles = typeof io.settingsLayer === 'object' && io.settingsLayer !== null
      ? (io.settingsLayer as { files?: unknown }).files
      : undefined;
    const selection = addExtensions(
      mergeFileSelection([editorFiles, config.files], message => warnings.push(message)),
      options.extensions,
      message => warnings.push(message),
    );
    const files = discoverFiles(options.inputs, options.projectRoot, selection);
    // One checker per project scope: a nested `hinmil.config.json` (an
    // application in a monorepo) brings its own globals, types directory and
    // overrides.  An explicit `--config` applies to every file.
    const checkers = new Map<string, ProjectChecker>();
    const checkerFor = (file: string): ProjectChecker => {
      const scope = options.configPath ? options.projectRoot : findScopeRoot(file, options.projectRoot);
      let checker = checkers.get(scope);
      if (!checker) {
        checker = new ProjectChecker(scope, {
          config: scope === options.projectRoot
            ? { ...withLevels(config, options.levels), files: selection }
            : withLevels(loadProjectConfig(scope), options.levels),
          settingsLayer: io.settingsLayer,
          warn: (message) => warnings.push(message),
        });
        checkers.set(scope, checker);
      }
      return checker;
    };
    const diagnostics: FileDiagnostic[] = [];
    let warningCount = 0;
    for (const file of files) {
      const result = checkerFor(file).checkFile(file);
      for (const diagnostic of result.diagnostics) {
        if (diagnostic.severity === DiagnosticSeverity.Warning
            && isReported(diagnostic, { ...options, quiet: false })) warningCount++;
        if (isReported(diagnostic, options)) diagnostics.push({ file, diagnostic });
      }
    }
    diagnostics.sort(compareDiagnostics);

    if (options.format === 'json') {
      io.stdout(`${JSON.stringify({
        project: options.projectRoot,
        checkedFiles: files,
        warnings,
        diagnostics: diagnostics.map(({ file, diagnostic }) => ({
          file,
          severity: severityName(diagnostic.severity),
          code: diagnostic.code ?? null,
          message: diagnostic.message,
          range: diagnostic.range,
        })),
      }, null, 2)}\n`);
    } else {
      for (const warning of warnings) io.stderr(`${warning}\n`);
      const output: OutputOptions = {
        projectRoot: options.projectRoot,
        color: options.color ?? io.color ?? false,
        frame: options.frame,
        readSource: (file) => {
          try { return fs.readFileSync(file, 'utf8'); } catch { return undefined; }
        },
      };
      if (options.summary) io.stdout(formatSummary(diagnostics, describeCode, output));
      else io.stdout(options.format === 'compact' ? formatCompact(diagnostics, output) : formatStylish(diagnostics, output));
      io.stdout(formatTotal(diagnostics, files.length, output.color));
    }
    const failed = diagnostics.some(({ diagnostic }) => (diagnostic.severity ?? DiagnosticSeverity.Error) === DiagnosticSeverity.Error);
    if (options.maxWarnings !== undefined && warningCount > options.maxWarnings) {
      io.stderr(`hinmil: ${warningCount} warning${warningCount === 1 ? '' : 's'}, more than --max-warnings ${options.maxWarnings}\n`);
      return 1;
    }
    return failed ? 1 : 0;
  } catch (error) {
    io.stderr(`hinmil: ${error instanceof Error ? error.message : String(error)}\n`);
    return 2;
  }
}

if (require.main === module) {
  // `hinmil . | head`: the reader stops early.  That is no crash, and the
  // exit code still tells the result.
  process.stdout.on('error', (error: NodeJS.ErrnoException) => {
    if (error.code !== 'EPIPE') throw error;
  });
  process.exitCode = runCli(process.argv.slice(2));
}

export { discoverFiles, loadExplicitConfig };
