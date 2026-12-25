// Runs the playground's browser bundle (site/playground/worker.js, built by
// scripts/build-playground.ts) inside a Node `vm` context that looks like a
// web worker, and talks LSP to it the way the page does.  This checks the
// real browser build: the shims, the in-memory file system and the bundled
// stubs, not the Node server.

import * as fs from 'fs';
import * as vm from 'vm';

type Json = any; // eslint-disable-line @typescript-eslint/no-explicit-any

export const PLAYGROUND_URI = 'file:///playground/main.js';

export interface PlaygroundDiagnostic {
  line: number; // 1-based
  code: string | number | undefined;
  message: string;
  severity: number;
}

export class PlaygroundWorker {
  private listeners: Array<(e: { data: Json }) => void> = [];
  private worker: { onmessage?: ((e: { data: Json }) => void) | null } = {};
  private pending = new Map<number, (result: Json) => void>();
  private nextId = 1;
  private version = 0;
  private diagnosticsWaiters: Array<(d: Json) => void> = [];
  private timers = new Set<NodeJS.Timeout>();

  private track(handle: NodeJS.Timeout): NodeJS.Timeout {
    this.timers.add(handle);
    return handle;
  }

  /** Stop the server's timers (a real worker is simply terminated). */
  dispose(): void {
    for (const handle of this.timers) clearTimeout(handle);
    this.timers.clear();
  }

  constructor(bundlePath: string) {
    const worker = this.worker as Json;
    Object.assign(worker, {
      onmessage: null,
      addEventListener: (type: string, fn: (e: { data: Json }) => void) => { if (type === 'message') this.listeners.push(fn); },
      removeEventListener: () => { /* not needed */ },
      postMessage: (msg: Json) => this.fromServer(msg),
    });
    const context = vm.createContext({
      self: worker, console: { log() {}, warn() {}, error() {}, info() {} },
      setTimeout: (fn: (...a: unknown[]) => void, ms?: number, ...args: unknown[]) => this.track(setTimeout(() => fn(...args), ms)),
      clearTimeout: (h: NodeJS.Timeout) => { this.timers.delete(h); clearTimeout(h); },
      setInterval: (fn: (...a: unknown[]) => void, ms?: number, ...args: unknown[]) => this.track(setInterval(() => fn(...args), ms)),
      clearInterval: (h: NodeJS.Timeout) => { this.timers.delete(h); clearInterval(h); },
      queueMicrotask, performance,
      URL, TextEncoder, TextDecoder, BigInt,
    });
    vm.runInContext(fs.readFileSync(bundlePath, 'utf8'), context);
  }

  private toServer(msg: Json): void {
    // vscode-jsonrpc's BrowserMessageReader listens through `onmessage`.
    for (const listener of this.listeners) listener({ data: msg });
    this.worker.onmessage?.({ data: msg });
  }

  private fromServer(msg: Json): void {
    if (msg.id !== undefined && msg.method === undefined) {
      this.pending.get(msg.id)?.(msg.error ? { error: msg.error } : msg.result);
      this.pending.delete(msg.id);
    } else if (msg.id !== undefined) {
      // A request from the server: configuration gets empty settings, the
      // rest (registrations, progress) a plain acknowledgement.
      const result = msg.method === 'workspace/configuration' ? msg.params.items.map(() => ({})) : null;
      this.toServer({ jsonrpc: '2.0', id: msg.id, result });
    } else if (msg.method === 'textDocument/publishDiagnostics' && msg.params.uri === PLAYGROUND_URI && msg.params.version === this.version) {
      // Only the answer to the latest text: the server may check the previous
      // example once more (its settings arrive late) after this one was sent.
      const waiters = this.diagnosticsWaiters;
      this.diagnosticsWaiters = [];
      for (const w of waiters) w(msg.params);
    }
  }

  request(method: string, params: Json): Promise<Json> {
    const id = this.nextId++;
    return new Promise(resolve => {
      this.pending.set(id, resolve);
      this.toServer({ jsonrpc: '2.0', id, method, params });
    });
  }

  notify(method: string, params: Json): void {
    this.toServer({ jsonrpc: '2.0', method, params });
  }

  /** Start the server, with extra workspace files (paths relative to the
   *  workspace, as an example loaded with #load=… brings them). */
  async start(files: Record<string, string> = {}): Promise<void> {
    this.toServer({ playgroundFiles: files });
    await this.request('initialize', {
      processId: null,
      rootUri: 'file:///playground',
      workspaceFolders: [{ uri: 'file:///playground', name: 'playground' }],
      capabilities: { textDocument: { hover: { contentFormat: ['markdown'] } } },
    });
    this.notify('initialized', {});
  }

  /** Open (first call) or replace the document, and wait for its diagnostics. */
  async check(text: string): Promise<PlaygroundDiagnostic[]> {
    const published = new Promise<Json>(resolve => this.diagnosticsWaiters.push(resolve));
    this.version++;
    if (this.version === 1) {
      this.notify('textDocument/didOpen', { textDocument: { uri: PLAYGROUND_URI, languageId: 'javascript', version: 1, text } });
    } else {
      // Via an empty document, as the page does when it loads an example
      // (site/playground/playground.js: otherwise the server may wait for a
      // word it thinks is being typed).
      this.notify('textDocument/didChange', { textDocument: { uri: PLAYGROUND_URI, version: this.version }, contentChanges: [{ text: '' }] });
      this.version++;
      this.notify('textDocument/didChange', { textDocument: { uri: PLAYGROUND_URI, version: this.version }, contentChanges: [{ text }] });
    }
    const params = await published;
    return params.diagnostics.map((d: Json) => ({
      line: d.range.start.line + 1, code: d.code, message: d.message, severity: d.severity,
    }));
  }

  async hover(line: number, character: number): Promise<string | null> {
    const result = await this.request('textDocument/hover', {
      textDocument: { uri: PLAYGROUND_URI }, position: { line: line - 1, character },
    });
    if (!result) return null;
    const contents = result.contents;
    return typeof contents === 'string' ? contents : Array.isArray(contents) ? contents.map((c: Json) => c.value ?? c).join('\n') : contents.value;
  }

}
