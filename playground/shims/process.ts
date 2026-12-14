// The few Node globals the server touches, for the browser build (injected
// by esbuild, see scripts/build-playground.ts).

const start = Date.now();

export const process = {
  env: {} as Record<string, string | undefined>,
  argv: [] as string[],
  platform: 'linux',
  version: 'v20.0.0',
  versions: {} as Record<string, string>,
  cwd: (): string => '/playground',
  hrtime: Object.assign(
    (prev?: [number, number]): [number, number] => {
      const ms = performance.now();
      const now: [number, number] = [Math.floor(ms / 1000), Math.round((ms % 1000) * 1e6)];
      if (!prev) return now;
      let s = now[0] - prev[0];
      let ns = now[1] - prev[1];
      if (ns < 0) { s -= 1; ns += 1e9; }
      return [s, ns];
    },
    { bigint: (): bigint => BigInt(Math.round(performance.now() * 1e6)) },
  ),
  uptime: (): number => (Date.now() - start) / 1000,
  memoryUsage: (): { heapUsed: number; rss: number } => ({ heapUsed: 0, rss: 0 }),
  on: (): void => { /* no process events in a worker */ },
  exit: (): void => { /* the page owns the worker */ },
  nextTick: (fn: (...args: unknown[]) => void, ...args: unknown[]): void => { queueMicrotask(() => fn(...args)); },
  stdout: { write: (): boolean => true },
  stderr: { write: (): boolean => true },
};

export const setImmediate = (fn: (...args: unknown[]) => void, ...args: unknown[]): ReturnType<typeof setTimeout> =>
  setTimeout(() => fn(...args), 0);
export const clearImmediate = (handle: ReturnType<typeof setTimeout>): void => clearTimeout(handle);
