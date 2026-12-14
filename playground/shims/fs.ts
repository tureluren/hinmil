// An in-memory stand-in for Node's `fs`, used by the browser build of the
// language server (the playground).  It holds the bundled type stubs and the
// playground's example packages; the code in the editor itself reaches the
// server as an open document, not as a file.  Only the synchronous calls the
// server makes are here.

const files = new Map<string, string>();
const dirs = new Set<string>(['/']);

function normalize(p: string): string {
  const parts: string[] = [];
  for (const part of String(p).split('/')) {
    if (part === '' || part === '.') continue;
    if (part === '..') parts.pop();
    else parts.push(part);
  }
  return '/' + parts.join('/');
}

function parentOf(p: string): string {
  const i = p.lastIndexOf('/');
  return i <= 0 ? '/' : p.slice(0, i);
}

function addDirs(p: string): void {
  for (let d = parentOf(p); !dirs.has(d); d = parentOf(d)) dirs.add(d);
}

/** Put files in the file system (absolute path → text). */
export function mount(entries: Record<string, string>): void {
  for (const [p, text] of Object.entries(entries)) writeFileSync(p, text);
}

function enoent(op: string, p: string): Error {
  const err = new Error(`ENOENT: no such file or directory, ${op} '${p}'`) as Error & { code: string };
  err.code = 'ENOENT';
  return err;
}

class Stats {
  constructor(private readonly dir: boolean, readonly size: number) {}
  isFile(): boolean { return !this.dir; }
  isDirectory(): boolean { return this.dir; }
  isSymbolicLink(): boolean { return false; }
  readonly mtimeMs = 0;
  readonly mtime = new Date(0);
}

class Dirent {
  constructor(readonly name: string, private readonly dir: boolean) {}
  isFile(): boolean { return !this.dir; }
  isDirectory(): boolean { return this.dir; }
  isSymbolicLink(): boolean { return false; }
}

export function readFileSync(p: string, _options?: unknown): string {
  const text = files.get(normalize(p));
  if (text === undefined) throw enoent('open', p);
  return text;
}

export function writeFileSync(p: string, text: string, _options?: unknown): void {
  const n = normalize(p);
  files.set(n, String(text));
  addDirs(n);
}

export function existsSync(p: string): boolean {
  const n = normalize(p);
  return files.has(n) || dirs.has(n);
}

export function statSync(p: string, options?: { throwIfNoEntry?: boolean }): Stats | undefined {
  const n = normalize(p);
  if (files.has(n)) return new Stats(false, files.get(n)!.length);
  if (dirs.has(n)) return new Stats(true, 0);
  if (options && options.throwIfNoEntry === false) return undefined;
  throw enoent('stat', p);
}

export const lstatSync = statSync;

export function readdirSync(p: string, options?: { withFileTypes?: boolean }): Array<string | Dirent> {
  const n = normalize(p);
  if (!dirs.has(n)) throw enoent('scandir', p);
  const prefix = n === '/' ? '/' : n + '/';
  const names = new Map<string, boolean>();
  for (const f of files.keys()) {
    if (f.startsWith(prefix) && !f.slice(prefix.length).includes('/')) names.set(f.slice(prefix.length), false);
  }
  for (const d of dirs) {
    if (d !== n && d.startsWith(prefix) && !d.slice(prefix.length).includes('/')) names.set(d.slice(prefix.length), true);
  }
  const sorted = [...names.keys()].sort();
  return options && options.withFileTypes ? sorted.map(name => new Dirent(name, names.get(name)!)) : sorted;
}

export function realpathSync(p: string): string {
  const n = normalize(p);
  if (!files.has(n) && !dirs.has(n)) throw enoent('realpath', p);
  return n;
}
realpathSync.native = realpathSync;

// The server never watches files in the browser: the client does not offer
// dynamic file-watcher registration.
export function watch(): { close(): void } { return { close() { /* nothing */ } }; }

export default {
  mount, readFileSync, writeFileSync, existsSync, statSync, lstatSync, readdirSync, realpathSync, watch, Stats, Dirent,
};
export { Stats, Dirent };
