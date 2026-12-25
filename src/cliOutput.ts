// ============================================================================
// How the command-line checker prints what it found.
//
// Plain language: a list of diagnostics goes in, text for a person comes out.
// `stylish` shows each problem with the line it is about, `compact` puts one
// problem on one line (for grep and editors), and the closing summary tells
// how many there are and which kinds occur most.
// ============================================================================

import * as path from 'path';
import { Diagnostic, DiagnosticSeverity } from 'vscode-languageserver/node';

export interface FileDiagnostic {
  file: string;
  diagnostic: Diagnostic;
}

export interface OutputOptions {
  projectRoot: string;
  color: boolean;
  /** Show the source line below each message. */
  frame: boolean;
  /** Text of a file, for the source line. */
  readSource: (file: string) => string | undefined;
}

type Paint = (text: string) => string;

const paint = (on: boolean, open: number, close: number): Paint =>
  on ? text => `\u001b[${open}m${text}\u001b[${close}m` : text => text;

const palette = (on: boolean) => ({
  bold: paint(on, 1, 22),
  dim: paint(on, 2, 22),
  red: paint(on, 31, 39),
  green: paint(on, 32, 39),
  yellow: paint(on, 33, 39),
  cyan: paint(on, 36, 39),
});

type Palette = ReturnType<typeof palette>;

export function severityName(severity?: DiagnosticSeverity): string {
  switch (severity) {
    case DiagnosticSeverity.Warning: return 'warning';
    case DiagnosticSeverity.Information: return 'information';
    case DiagnosticSeverity.Hint: return 'hint';
    default: return 'error';
  }
}

function severityPaint(colors: Palette, severity?: DiagnosticSeverity): Paint {
  switch (severity) {
    case DiagnosticSeverity.Warning: return colors.yellow;
    case DiagnosticSeverity.Information: return colors.cyan;
    case DiagnosticSeverity.Hint: return colors.dim;
    default: return colors.red;
  }
}

const plural = (count: number, word: string): string => `${count} ${word}${count === 1 ? '' : 's'}`;

const codeName = (diagnostic: Diagnostic): string =>
  diagnostic.code === undefined ? '' : `HM${diagnostic.code}`;

const relativeTo = (root: string, file: string): string => path.relative(root, file) || path.basename(file);

/** Longest part of a source line that is shown; the rest becomes `…`. */
const FRAME_WIDTH = 120;

/**
 * The source line a diagnostic is about, with a marker below it:
 *
 *     5 | const firstLine = lineTotal ({ quantity: "2" });
 *       |                                          ^^^
 *
 * Tabs become one space, so that the marker stays below its text.
 */
export function codeFrame(source: string, diagnostic: Diagnostic, mark: Paint = text => text, dim: Paint = text => text): string[] {
  const { start, end } = diagnostic.range;
  const line = source.split(/\r?\n/)[start.line];
  if (line === undefined || line.trim() === '') return [];
  const indent = line.length - line.trimStart().length;
  const text = line.replace(/\t/g, ' ');
  // Drop the indentation, and for a very long line also what comes far before.
  const from = Math.max(Math.min(indent, start.character), start.character - Math.floor(FRAME_WIDTH / 2));
  const cutStart = from > indent;
  const shown = text.slice(from, from + FRAME_WIDTH);
  const cutEnd = text.length > from + FRAME_WIDTH;
  const stop = end.line === start.line ? end.character : text.length;
  const width = Math.max(1, Math.min(stop, from + shown.length) - start.character);
  const gutter = String(start.line + 1);
  const offset = start.character - from + (cutStart ? 1 : 0);
  return [
    `${dim(`${gutter} |`)} ${cutStart ? '…' : ''}${shown}${cutEnd ? '…' : ''}`,
    `${dim(`${' '.repeat(gutter.length)} |`)} ${' '.repeat(Math.max(0, offset))}${mark('^'.repeat(width))}`,
  ];
}

/** One problem per line: `file:line:column severity HMcode message`. */
export function formatCompact(problems: readonly FileDiagnostic[], options: OutputOptions): string {
  return problems.map(({ file, diagnostic }) => {
    const { line, character } = diagnostic.range.start;
    const code = codeName(diagnostic);
    return `${relativeTo(options.projectRoot, file)}:${line + 1}:${character + 1} ${severityName(diagnostic.severity)}${
      code && ` ${code}`} ${diagnostic.message.replace(/\s*\n\s*/g, ' ')}\n`;
  }).join('');
}

/** One block per problem: where it is, what is wrong and the source line. */
export function formatStylish(problems: readonly FileDiagnostic[], options: OutputOptions): string {
  const colors = palette(options.color);
  const sources = new Map<string, string | undefined>();
  const sourceOf = (file: string): string | undefined => {
    if (!sources.has(file)) sources.set(file, options.readSource(file));
    return sources.get(file);
  };
  return problems.map(({ file, diagnostic }) => {
    const { line, character } = diagnostic.range.start;
    const tint = severityPaint(colors, diagnostic.severity);
    const code = codeName(diagnostic);
    const head = `${colors.bold(relativeTo(options.projectRoot, file))}${colors.dim(`:${line + 1}:${character + 1}`)} ${
      tint(severityName(diagnostic.severity))}${code && ` ${colors.dim(code)}`}`;
    const message = diagnostic.message.split('\n').map(text => `  ${text}`);
    const source = options.frame ? sourceOf(file) : undefined;
    const frame = source === undefined ? [] : codeFrame(source, diagnostic, tint, colors.dim).map(text => `  ${text}`);
    return `${[head, ...message, ...(frame.length > 0 ? ['', ...frame] : [])].join('\n')}\n\n`;
  }).join('');
}

/** `3 problems (2 errors, 1 warning) in 2 of 40 files`. */
export function formatTotal(problems: readonly FileDiagnostic[], checked: number, color: boolean): string {
  const colors = palette(color);
  if (problems.length === 0) return `${colors.green('0 problems')} in ${plural(checked, 'file')}\n`;
  const order = [
    [DiagnosticSeverity.Error, 'error'], [DiagnosticSeverity.Warning, 'warning'],
    [DiagnosticSeverity.Information, 'information'], [DiagnosticSeverity.Hint, 'hint'],
  ] as const;
  const parts = order.flatMap(([severity, name]) => {
    const count = problems.filter(({ diagnostic }) => (diagnostic.severity ?? DiagnosticSeverity.Error) === severity).length;
    return count === 0 ? [] : [severityPaint(colors, severity)(name === 'information' ? `${count} information` : plural(count, name))];
  });
  const files = new Set(problems.map(({ file }) => file)).size;
  return `${colors.bold(plural(problems.length, 'problem'))} (${parts.join(', ')}) in ${files} of ${plural(checked, 'file')}\n`;
}

/** Two small tables: how often each code occurs, and the files with the most problems. */
export function formatSummary(
  problems: readonly FileDiagnostic[], describe: (code: number) => string, options: OutputOptions,
): string {
  if (problems.length === 0) return '';
  const colors = palette(options.color);
  const count = (keys: string[]): Array<[string, number]> => {
    const counts = new Map<string, number>();
    for (const key of keys) counts.set(key, (counts.get(key) ?? 0) + 1);
    return [...counts].sort((left, right) => right[1] - left[1] || left[0].localeCompare(right[0]));
  };
  const table = (title: string, rows: Array<[string, number]>, label: (key: string) => string): string => {
    const width = String(rows[0][1]).length;
    return `${colors.bold(title)}\n${rows.map(([key, n]) => `  ${String(n).padStart(width)}  ${label(key)}\n`).join('')}\n`;
  };
  const codes = count(problems.map(({ diagnostic }) => String(diagnostic.code ?? '')));
  const files = count(problems.map(({ file }) => relativeTo(options.projectRoot, file)));
  const top = files.slice(0, 10);
  const more = files.length - top.length;
  return table('By code', codes, code => code === '' ? '(no code)' : `HM${code}  ${colors.dim(describe(Number(code)))}`)
    + table(more > 0 ? `By file (top 10 of ${files.length})` : 'By file', top, file => file);
}
