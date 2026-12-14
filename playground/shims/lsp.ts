// `vscode-languageserver/node` for the browser build: the same API, with a
// connection over the web worker's messages instead of stdio.

import {
  createConnection as createBrowserConnection,
  BrowserMessageReader,
  BrowserMessageWriter,
} from 'vscode-languageserver/browser';

export * from 'vscode-languageserver/browser';

// eslint-disable-next-line @typescript-eslint/no-explicit-any
export function createConnection(factories: any): any {
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  const worker = self as any;
  return createBrowserConnection(factories, new BrowserMessageReader(worker), new BrowserMessageWriter(worker));
}
