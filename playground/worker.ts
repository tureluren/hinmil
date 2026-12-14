// The playground's web worker: the HinMil language server, unchanged, on an
// in-memory file system.  The page talks to it over LSP messages
// (site/playground/playground.js).
//
// Layout of the file system:
//   /hinmil/hm-types-builtin/*.hm   the bundled stubs (React, Node built-ins)
//   /playground/                    the workspace; the editor's document is
//                                   /playground/main.js, and packages live
//                                   in /playground/node_modules
//
// The page's first message is not LSP: `{ playgroundFiles: { path: text } }`,
// extra workspace files (paths relative to /playground), e.g. the packages
// of an example loaded from a URL (#load=…).  The server starts after it.

import files from 'playground-files';
import { mount } from './shims/fs';
import { workspaceFiles } from './workspaceFiles';

mount(files);

const worker = self as unknown as { onmessage: ((event: { data: unknown }) => void) | null };

worker.onmessage = (event) => {
  const data = event.data as { playgroundFiles?: unknown } | null;
  mount(workspaceFiles(data?.playgroundFiles));
  worker.onmessage = null;
  // After the files are in place: the server reads its configuration, the
  // stubs and the packages from them.  It installs its own message handler.
  // eslint-disable-next-line @typescript-eslint/no-require-imports
  require('../src/server');
};
