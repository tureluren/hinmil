// The playground's web worker: the HinMil language server, unchanged, on an
// in-memory file system.  The page talks to it over LSP messages
// (site/playground/playground.js).
//
// Layout of the file system:
//   /hinmil/hm-types-builtin/*.hm   the bundled stubs (React, Node built-ins)
//   /playground/                    the workspace; the editor's document is
//                                   /playground/main.js (or .jsx), and
//                                   example packages live in node_modules

import files from 'playground-files';
import { mount } from './shims/fs';

mount(files);

// After the files are in place: the server reads its configuration and the
// stubs from them.
// eslint-disable-next-line @typescript-eslint/no-require-imports
require('../src/server');
