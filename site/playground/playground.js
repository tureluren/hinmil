// The HinMil playground: Monaco (the editor of VS Code) on the page, and the
// HinMil language server in a web worker (worker.js, built by
// scripts/build-playground.ts).  The two talk the Language Server Protocol,
// the same messages VS Code sends; this file is the small client in between.
(function () {
  'use strict';

  var MONACO = 'https://cdn.jsdelivr.net/npm/monaco-editor@0.52.2/min';
  var DOC_URI = 'file:///playground/main.js';
  // Your last code, with the #load= link it was written against (its
  // packages' types come from there): { code, load }.
  var STORE_KEY = 'hinmil-playground-2';
  var examples = window.HINMIL_EXAMPLES || [];
  // The editor's settings (as `hinmil.*` in VS Code).  A function without a
  // signature is a hint here, not an information squiggle: several examples
  // show code with no annotations at all.  Its quick fix still adds one.
  var SETTINGS = { diagnostics: { missingSignatures: 'hint', debounceMs: 250 } };

  var $ = function (id) { return document.getElementById(id); };
  var statusEl = $('status');
  function setStatus(text, cls) {
    statusEl.textContent = text;
    statusEl.className = 'pg-status' + (cls ? ' ' + cls : '');
  }

  // -------------------------------------------------------------------------
  // The language server in a worker, as JSON-RPC
  // -------------------------------------------------------------------------

  var worker = new Worker('worker.js');
  var nextId = 1;
  var pending = {};
  var onDiagnostics = function () {};

  worker.onmessage = function (event) {
    var msg = event.data;
    if (msg.id !== undefined && msg.method === undefined) {
      var resolve = pending[msg.id];
      delete pending[msg.id];
      if (resolve) resolve(msg.error ? null : msg.result);
    } else if (msg.id !== undefined) {
      // A request from the server: the playground's settings, and every
      // registration accepted.
      var result = msg.method === 'workspace/configuration' ? msg.params.items.map(function () { return SETTINGS; }) : null;
      worker.postMessage({ jsonrpc: '2.0', id: msg.id, result: result });
    } else if (msg.method === 'textDocument/publishDiagnostics') {
      if (msg.params.uri === DOC_URI) onDiagnostics(msg.params.diagnostics);
    } else if (msg.method === 'window/logMessage' && msg.params.type === 1) {
      console.error(msg.params.message);
    }
  };
  worker.onerror = function (e) {
    setStatus('The type checker failed to start', 'err');
    console.error(e);
  };

  function request(method, params) {
    var id = nextId++;
    return new Promise(function (resolve) {
      pending[id] = resolve;
      worker.postMessage({ jsonrpc: '2.0', id: id, method: method, params: params });
    });
  }
  function notify(method, params) {
    worker.postMessage({ jsonrpc: '2.0', method: method, params: params });
  }

  // -------------------------------------------------------------------------
  // Examples from elsewhere: #load=<url> fetches a JSON file with examples and
  // the files they need (packages with their HinMil types, under
  // node_modules).  A library can host one to offer a ready-made playground:
  //   { "hinmilPlayground": 1,
  //     "examples": [{ "id", "title", "description", "code" }],
  //     "files": { "node_modules/<pkg>/package.json": "…", … } }
  // The files go to the worker's in-memory workspace before the server
  // starts; nothing in them runs.
  // -------------------------------------------------------------------------

  var MAX_LOAD_BYTES = 4 * 1024 * 1024;
  var hashParams = new URLSearchParams(location.hash.slice(1));
  var loadUrl = hashParams.get('load');

  function readSaved() {
    try {
      // The first version kept only the code, without its #load= link: such
      // code came back without the packages it imports.
      localStorage.removeItem('hinmil-playground');
      var saved = JSON.parse(localStorage.getItem(STORE_KEY) || 'null');
      if (saved && typeof saved.code === 'string' && saved.code.trim()) {
        return { code: saved.code, load: typeof saved.load === 'string' ? saved.load : null };
      }
    } catch (e) { /* private mode, or damaged */ }
    return null;
  }
  function save(code) {
    try { localStorage.setItem(STORE_KEY, JSON.stringify({ code: code, load: loadUrl || null })); } catch (e) { /* private mode */ }
  }
  // A plain visit continues with your last code, and with the examples and
  // packages it was written against.
  var saved = location.hash.length > 1 ? null : readSaved();
  if (saved && saved.load) loadUrl = saved.load;

  function isText(v) { return typeof v === 'string'; }
  function fetchExamples(url) {
    var target;
    try { target = new URL(url, location.href); } catch (e) { return Promise.reject(new Error('not a URL')); }
    if (target.protocol !== 'https:' && target.origin !== location.origin) return Promise.reject(new Error('only https links'));
    return fetch(target.href, { credentials: 'omit' }).then(function (response) {
      if (!response.ok) throw new Error('HTTP ' + response.status);
      return response.text();
    }).then(function (text) {
      if (text.length > MAX_LOAD_BYTES) throw new Error('larger than 4 MB');
      var data = JSON.parse(text);
      if (!data || data.hinmilPlayground !== 1) throw new Error('not a HinMil playground file');
      var list = (Array.isArray(data.examples) ? data.examples : []).filter(function (e) {
        return e && isText(e.id) && isText(e.title) && isText(e.code);
      }).map(function (e) {
        return { id: e.id, title: e.title, description: isText(e.description) ? e.description : '', code: e.code, loaded: true };
      });
      var files = {};
      Object.keys(data.files || {}).forEach(function (k) { if (isText(data.files[k])) files[k] = data.files[k]; });
      var name = isText(data.name) && data.name.trim() ? data.name.trim().slice(0, 40) : null;
      return { url: url, host: target.host, name: name, examples: list, files: files };
    });
  }

  // Libraries whose examples are always in the menu, after HinMil's own.
  // Each hosts its playground file itself (the #load= format above).
  var LIBRARIES = [
    'https://raw.githubusercontent.com/tureluren/refql/main/playground/hinmil.json'
  ];
  var LIBRARY_TIMEOUT_MS = 5000;

  function withTimeout(promise, ms) {
    return Promise.race([promise, new Promise(function (_, reject) {
      setTimeout(function () { reject(new Error('timed out')); }, ms);
    })]);
  }

  var loadError = null;
  var ownBundle = loadUrl
    ? fetchExamples(loadUrl).catch(function (err) {
      loadError = 'Could not load the examples from ' + loadUrl + ' (' + err.message + ').';
      return null;
    })
    : Promise.resolve(null);
  // A library that does not answer in time is left out, without a message.
  var libraryBundles = Promise.all(LIBRARIES.filter(function (url) { return url !== loadUrl; }).map(function (url) {
    return withTimeout(fetchExamples(url), LIBRARY_TIMEOUT_MS).then(function (bundle) {
      bundle.library = true;
      return bundle;
    }, function () { return null; });
  })).then(function (list) { return list.filter(Boolean); });
  var loaded = Promise.all([ownBundle, libraryBundles]).then(function (r) {
    return { own: r[0], libraries: r[1] };
  });

  var serverReady = loaded.then(function (bundles) {
    var files = {};
    var all = bundles.libraries.concat(bundles.own ? [bundles.own] : []);
    all.forEach(function (bundle) {
      bundle.examples.forEach(function (ex) { ex.bundle = bundle; });
      Object.keys(bundle.files).forEach(function (k) { files[k] = bundle.files[k]; });
    });
    examples = (bundles.own ? bundles.own.examples : []).concat(examples);
    bundles.libraries.forEach(function (bundle) { examples = examples.concat(bundle.examples); });
    worker.postMessage({ playgroundFiles: files });
    return request('initialize', {
    processId: null,
    rootUri: 'file:///playground',
    workspaceFolders: [{ uri: 'file:///playground', name: 'playground' }],
    capabilities: {
      textDocument: {
        hover: { contentFormat: ['markdown', 'plaintext'] },
        completion: { completionItem: { snippetSupport: true, documentationFormat: ['markdown', 'plaintext'], labelDetailsSupport: true } },
        signatureHelp: { signatureInformation: { documentationFormat: ['markdown', 'plaintext'], parameterInformation: { labelOffsetSupport: true } } },
        definition: { linkSupport: false },
        publishDiagnostics: { relatedInformation: false },
      },
    },
    });
  }).then(function () { notify('initialized', {}); });

  // -------------------------------------------------------------------------
  // Highlighting: JavaScript, plus HinMil signatures inside comments, in the
  // colours the VS Code extension uses (Dark+).
  // -------------------------------------------------------------------------

  var KEYWORDS = /^(const|let|var|function|class|new|this|typeof|instanceof|extends|null|undefined|true|false|async|in|of|void|delete|super|static|get|set)$/;
  var CONTROL = /^(return|if|else|import|from|export|default|await|for|while|do|switch|case|break|continue|throw|try|catch|finally|yield|as)$/;
  var TYPE_RE = /(\s+)|(::|->|~>|=>|\.\.\.|\|)|([A-Z][\w$]*)|([a-z_$][\w$]*)(?=\s*::)|([a-z_$][\w$]*)|('[^']*')|([{}\[\](),])|(.)/g;

  function typeTokens(src, offset, out) {
    var m;
    TYPE_RE.lastIndex = 0;
    while ((m = TYPE_RE.exec(src))) {
      var at = offset + m.index;
      if (m[1]) continue;
      out.push({ startIndex: at, scopes: m[2] ? 'hm.op' : m[3] ? 'hm.con' : m[4] ? 'hm.field' : m[5] ? 'hm.var' : m[6] ? 'hm.str' : m[7] ? 'hm.punc' : 'hm.op' });
    }
  }

  // A line comment (`//` at `at`): a signature, a directive, an announced
  // type (`// → T`) or error (`// ✗ …`), or plain text.  Returns whether it
  // starts or continues a signature.
  function commentTokens(line, at, state, out) {
    var body = line.slice(at + 2);
    var lead = /^\s*/.exec(body)[0].length;
    var start = at + 2 + lead;
    var m;
    out.push({ startIndex: at, scopes: 'comment.slash' });
    var ownLine = /^\s*$/.test(line.slice(0, at));
    if ((m = /^(✗.*)$/.exec(body.slice(lead)))) { out.push({ startIndex: start, scopes: 'hm.err' }); return false; }
    if ((m = /^(→)(.*)$/.exec(body.slice(lead)))) {
      out.push({ startIndex: start, scopes: 'hm.hint' });
      typeTokens(m[2], start + 1, out);
      return false;
    }
    if ((m = /^(::[\w-]+)(.*)$/.exec(body.slice(lead)))) {
      out.push({ startIndex: start, scopes: 'hm.dir' });
      typeTokens(m[2], start + m[1].length, out);
      return ownLine;
    }
    if ((m = /^([\w$]+(?:[#.][\w$@]+)?)(\s*)(::)(.*)$/.exec(body.slice(lead)))) {
      out.push({ startIndex: start, scopes: 'hm.name' });
      out.push({ startIndex: start + m[1].length + m[2].length, scopes: 'hm.op' });
      typeTokens(m[4], start + m[1].length + m[2].length + 2, out);
      return ownLine;
    }
    // The next lines of a signature that spans several comment lines.
    if (state.sig && ownLine && /\S/.test(body)) {
      typeTokens(body, at + 2, out);
      return true;
    }
    out.push({ startIndex: at, scopes: 'comment' });
    return false;
  }

  function State(mode, sig) { this.mode = mode; this.sig = sig; }
  State.prototype.clone = function () { return new State(this.mode, this.sig); };
  State.prototype.equals = function (o) { return o && o.mode === this.mode && o.sig === this.sig; };

  var CODE_RE = /(\s+)|(\/\/)|(\/\*)|("(?:[^"\\]|\\.)*"?|'(?:[^'\\]|\\.)*'?)|(`)|(\d[\d_]*(?:\.\d+)?(?:e[+-]?\d+)?n?|0x[\da-f]+)|(<\/?(?=[A-Za-z]))|(=>|===|!==|==|!=|>=|<=|&&|\|\||\?\?|\?\.|\.\.\.|\*\*|[-+*\/%=<>!?:&|^~])|([A-Za-z_$][\w$]*)|([{}()\[\];,.])|(.)/gi;

  function tokenize(line, state) {
    var out = [];
    var next = new State(state.mode, false);
    var pos = 0;
    var sigLine = false;
    var prev = '';
    var tagName = false;

    function closeBlock() {
      var end = line.indexOf('*/', pos);
      out.push({ startIndex: pos, scopes: 'comment' });
      if (end < 0) { pos = line.length; return; }
      pos = end + 2;
      next.mode = 'code';
    }
    function closeTemplate() {
      out.push({ startIndex: pos, scopes: 'string' });
      for (var i = pos; i < line.length; i++) {
        if (line[i] === '\\') { i++; continue; }
        if (line[i] === '`') { pos = i + 1; next.mode = 'code'; return; }
      }
      pos = line.length;
    }

    if (next.mode === 'block') closeBlock();
    else if (next.mode === 'template') closeTemplate();

    while (pos < line.length && next.mode === 'code') {
      CODE_RE.lastIndex = pos;
      var m = CODE_RE.exec(line);
      if (!m) break;
      var at = m.index;
      pos = CODE_RE.lastIndex;
      if (m[1]) continue;
      if (m[2]) { sigLine = commentTokens(line, at, state, out); pos = line.length; break; }
      if (m[3]) { pos = at; closeBlockFrom(at); continue; }
      if (m[4]) out.push({ startIndex: at, scopes: 'string' });
      else if (m[5]) { pos = at + 1; out.push({ startIndex: at, scopes: 'string' }); next.mode = 'template'; closeTemplate(); }
      else if (m[6]) out.push({ startIndex: at, scopes: 'number' });
      // `<Name` / `</Name` starts a JSX tag unless it follows a value (`a < b`).
      else if (m[7] && !/[\w$)\]]\s*$/.test(line.slice(0, at))) { out.push({ startIndex: at, scopes: 'delimiter.tag' }); tagName = true; }
      else if (m[7] || m[8]) out.push({ startIndex: at, scopes: 'operator' });
      else if (m[9]) {
        var w = m[9];
        var rest = line.slice(pos);
        var scope;
        if (tagName) { scope = /^[A-Z]/.test(w) ? 'type' : 'tag'; tagName = false; }
        else if (prev === '.') scope = /^\s*\(/.test(rest) ? 'function' : 'property';
        else if (KEYWORDS.test(w)) scope = 'keyword';
        else if (CONTROL.test(w)) scope = 'keyword.control';
        else if (/^[A-Z]/.test(w)) scope = 'type';
        else if (/^\s*=\s*(\(|[\w$]+\s*=>|async\b|function\b)/.test(rest) || /^\s*\(/.test(rest)) scope = 'function';
        else scope = 'variable';
        out.push({ startIndex: at, scopes: scope });
        prev = w;
        continue;
      } else if (m[10]) out.push({ startIndex: at, scopes: 'delimiter' });
      else out.push({ startIndex: at, scopes: '' });
      prev = m[0] === '.' || m[0] === '?.' ? '.' : m[0];
    }

    function closeBlockFrom(at) {
      pos = at + 2;
      out.push({ startIndex: at, scopes: 'comment' });
      var end = line.indexOf('*/', pos);
      if (end < 0) { pos = line.length; next.mode = 'block'; return; }
      pos = end + 2;
    }

    next.sig = sigLine;
    return { tokens: out, endState: next };
  }

  // The type language of hover cards (```hm blocks).
  function tokenizeType(line, state) {
    var out = [];
    typeTokens(line, 0, out);
    return { tokens: out, endState: state };
  }

  var THEME = {
    base: 'vs-dark',
    inherit: true,
    rules: [
      { token: 'keyword', foreground: '569cd6' },
      { token: 'keyword.control', foreground: 'c586c0' },
      { token: 'string', foreground: 'ce9178' },
      { token: 'number', foreground: 'b5cea8' },
      { token: 'function', foreground: 'dcdcaa' },
      { token: 'variable', foreground: '9cdcfe' },
      { token: 'property', foreground: '9cdcfe' },
      { token: 'type', foreground: '4ec9b0' },
      { token: 'tag', foreground: '569cd6' },
      { token: 'delimiter.tag', foreground: '808080' },
      { token: 'operator', foreground: 'd4d4d4' },
      { token: 'delimiter', foreground: 'd4d4d4' },
      { token: 'comment', foreground: '6a9955' },
      { token: 'comment.slash', foreground: '6a9955' },
      { token: 'hm.name', foreground: 'dcdcaa', fontStyle: 'bold' },
      { token: 'hm.op', foreground: 'd4d4d4' },
      { token: 'hm.con', foreground: '4ec9b0' },
      { token: 'hm.var', foreground: '9cdcfe', fontStyle: 'italic' },
      { token: 'hm.field', foreground: '9cdcfe' },
      { token: 'hm.str', foreground: 'ce9178' },
      { token: 'hm.punc', foreground: 'ffd700' },
      { token: 'hm.dir', foreground: 'c586c0', fontStyle: 'bold' },
      { token: 'hm.hint', foreground: '4ec9b0', fontStyle: 'bold' },
      { token: 'hm.err', foreground: 'f48771' },
    ],
    colors: { 'editor.background': '#1e1e1e' },
  };

  // -------------------------------------------------------------------------
  // Conversions between LSP and Monaco
  // -------------------------------------------------------------------------

  var toPosition = function (p) { return { line: p.lineNumber - 1, character: p.column - 1 }; };
  var toRange = function (r) {
    return { startLineNumber: r.start.line + 1, startColumn: r.start.character + 1, endLineNumber: r.end.line + 1, endColumn: r.end.character + 1 };
  };
  var fromRange = function (r) {
    return { start: { line: r.startLineNumber - 1, character: r.startColumn - 1 }, end: { line: r.endLineNumber - 1, character: r.endColumn - 1 } };
  };
  var markdown = function (doc) {
    if (!doc) return undefined;
    if (typeof doc === 'string') return { value: doc };
    return { value: doc.kind === 'plaintext' ? doc.value.replace(/[\\`*_{}[\]()#+\-.!<>]/g, '\\$&') : doc.value };
  };
  var COMPLETION_KINDS = ['Text', 'Text', 'Method', 'Function', 'Constructor', 'Field', 'Variable', 'Class', 'Interface', 'Module', 'Property', 'Unit', 'Value', 'Enum', 'Keyword', 'Snippet', 'Color', 'File', 'Reference', 'Folder', 'EnumMember', 'Constant', 'Struct', 'Event', 'Operator', 'TypeParameter'];
  var SEVERITIES; // set once Monaco has loaded

  var diagnostics = [];

  // -------------------------------------------------------------------------
  // The page
  // -------------------------------------------------------------------------

  function exampleById(id) {
    for (var i = 0; i < examples.length; i++) if (examples[i].id === id) return examples[i];
    return null;
  }

  // Share links carry the code in the URL fragment: compressed (deflate) and
  // base64url, so a link never reaches a server.
  function toBase64Url(bytes) {
    var s = '';
    for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);
    return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  }
  function fromBase64Url(text) {
    var s = atob(text.replace(/-/g, '+').replace(/_/g, '/'));
    var bytes = new Uint8Array(s.length);
    for (var i = 0; i < s.length; i++) bytes[i] = s.charCodeAt(i);
    return bytes;
  }
  function pipeThrough(bytes, stream) {
    return new Response(new Blob([bytes]).stream().pipeThrough(stream)).arrayBuffer().then(function (b) { return new Uint8Array(b); });
  }
  function encodeCode(code) {
    var bytes = new TextEncoder().encode(code);
    if (typeof CompressionStream === 'undefined') return Promise.resolve('code=' + toBase64Url(bytes));
    return pipeThrough(bytes, new CompressionStream('deflate-raw')).then(function (z) { return 'z=' + toBase64Url(z); });
  }
  function decodeHash() {
    var id = hashParams.get('example');
    if (id !== null) {
      var ex = exampleById(id);
      return Promise.resolve(ex ? { example: ex } : null);
    }
    var z = hashParams.get('z');
    var plain = hashParams.get('code');
    try {
      if (plain !== null) return Promise.resolve({ code: new TextDecoder().decode(fromBase64Url(plain)) });
      if (z !== null) {
        return pipeThrough(fromBase64Url(z), new DecompressionStream('deflate-raw'))
          .then(function (b) { return { code: new TextDecoder().decode(b) }; }, function () { return null; });
      }
    } catch (e) { /* a damaged link: fall through */ }
    return Promise.resolve(null);
  }

  /** Set the URL fragment, keeping `load=` (the examples stay available). */
  function setHash(fragment) {
    var parts = [];
    if (loadUrl) parts.push('load=' + encodeURIComponent(loadUrl));
    if (fragment) parts.push(fragment);
    history.replaceState(null, '', parts.length ? '#' + parts.join('&') : location.pathname);
  }

  function toast(text) {
    var el = document.createElement('div');
    el.className = 'pg-toast';
    el.textContent = text;
    document.body.appendChild(el);
    setTimeout(function () { el.remove(); }, 2200);
  }

  var select = $('example');
  function groupOf(bundle) {
    return { label: bundle.name || 'From ' + bundle.host, list: bundle.examples };
  }
  function fillExamples(bundles) {
    select.innerHTML = '';
    var groups = [];
    if (bundles && bundles.own && bundles.own.examples.length > 0) groups.push(groupOf(bundles.own));
    groups.push({ label: 'HinMil', list: window.HINMIL_EXAMPLES || [] });
    if (bundles) bundles.libraries.forEach(function (b) { if (b.examples.length > 0) groups.push(groupOf(b)); });
    if (groups.length === 1) groups[0].label = null;
    groups.forEach(function (group) {
      var parent = select;
      if (group.label) {
        parent = document.createElement('optgroup');
        parent.label = group.label;
        select.appendChild(parent);
      }
      group.list.forEach(function (ex) {
        var option = document.createElement('option');
        option.value = ex.id;
        option.textContent = ex.title;
        parent.appendChild(option);
      });
    });
    var custom = document.createElement('option');
    custom.value = '';
    custom.textContent = 'Your code';
    custom.hidden = true;
    select.appendChild(custom);
  }
  fillExamples(null);
  var ownLoaded = null;

  function showExample(ex) {
    select.value = ex ? ex.id : '';
    var text = ex ? ex.description : 'Your own code. Pick an example to start over.';
    if (ex && ex.bundle && !ex.bundle.library) text += (text ? ' ' : '') + '(Example from ' + ex.bundle.host + '.)';
    $('description').textContent = text;
  }

  function renderProblems(editor) {
    var list = $('problems');
    list.innerHTML = '';
    var shown = diagnostics.filter(function (d) { return d.severity !== 4; }).sort(function (x, y) {
      return x.range.start.line - y.range.start.line || x.range.start.character - y.range.start.character;
    });
    var errors = shown.filter(function (d) { return d.severity === 1; }).length;
    $('count').textContent = shown.length ? '(' + shown.length + ')' : '';
    if (shown.length === 0) {
      var none = document.createElement('li');
      none.className = 'none';
      none.textContent = '✓ No problems';
      list.appendChild(none);
    }
    shown.forEach(function (d) {
      var li = document.createElement('li');
      li.className = d.severity === 1 ? 'error' : d.severity === 2 ? 'warning' : 'info';
      li.textContent = d.message;
      var where = document.createElement('span');
      where.className = 'where';
      where.textContent = 'line ' + (d.range.start.line + 1) + (d.code !== undefined ? ' · HM' + d.code : '');
      li.appendChild(where);
      li.addEventListener('click', function () {
        var r = toRange(d.range);
        editor.setSelection(r);
        editor.revealRangeInCenter(r);
        editor.focus();
      });
      list.appendChild(li);
    });
    setStatus(errors ? errors + (errors === 1 ? ' error' : ' errors') : 'No errors', errors ? 'err' : 'ok');
  }

  // -------------------------------------------------------------------------
  // Monaco
  // -------------------------------------------------------------------------

  window.MonacoEnvironment = {
    getWorkerUrl: function () {
      return 'data:text/javascript;charset=utf-8,' + encodeURIComponent(
        "self.MonacoEnvironment = { baseUrl: '" + MONACO + "/' }; importScripts('" + MONACO + "/vs/base/worker/workerMain.js');");
    },
  };
  require.config({ paths: { vs: MONACO + '/vs' } });

  require(['vs/editor/editor.main'], function () {
    var monaco = window.monaco;
    SEVERITIES = { 1: monaco.MarkerSeverity.Error, 2: monaco.MarkerSeverity.Warning, 3: monaco.MarkerSeverity.Info, 4: monaco.MarkerSeverity.Hint };

    monaco.languages.register({ id: 'hinmil-js', extensions: ['.js', '.jsx'] });
    monaco.languages.register({ id: 'hm' });
    monaco.languages.setTokensProvider('hinmil-js', { getInitialState: function () { return new State('code', false); }, tokenize: tokenize });
    monaco.languages.setTokensProvider('hm', { getInitialState: function () { return new State('code', false); }, tokenize: tokenizeType });
    monaco.languages.setLanguageConfiguration('hinmil-js', {
      comments: { lineComment: '//', blockComment: ['/*', '*/'] },
      brackets: [['{', '}'], ['[', ']'], ['(', ')']],
      autoClosingPairs: [
        { open: '{', close: '}' }, { open: '[', close: ']' }, { open: '(', close: ')' },
        { open: '"', close: '"', notIn: ['string'] }, { open: "'", close: "'", notIn: ['string', 'comment'] }, { open: '`', close: '`', notIn: ['string', 'comment'] },
      ],
      wordPattern: /(-?\d*\.\d\w*)|([^\`\~\!\@\#\%\^\&\*\(\)\-\=\+\[\{\]\}\\\|\;\:\'\"\,\.\<\>\/\?\s]+)/g,
    });
    monaco.editor.defineTheme('hinmil-dark', THEME);

    var model = monaco.editor.createModel('', 'hinmil-js', monaco.Uri.parse(DOC_URI));
    var editor = monaco.editor.create($('editor'), {
      model: model,
      theme: 'hinmil-dark',
      fontSize: 14,
      fontFamily: 'ui-monospace, "SFMono-Regular", "JetBrains Mono", Menlo, Consolas, monospace',
      minimap: { enabled: false },
      automaticLayout: true,
      scrollBeyondLastLine: false,
      tabSize: 2,
      renderLineHighlight: 'line',
      fixedOverflowWidgets: true,
      hover: { delay: 250 },
      quickSuggestions: { other: true, comments: false, strings: false },
      padding: { top: 12 },
    });

    // --- the document ---------------------------------------------------
    var version = 1;
    var opened = false;
    var syncTimer = null;
    function sync() {
      syncTimer = null;
      version++;
      notify('textDocument/didChange', { textDocument: { uri: DOC_URI, version: version }, contentChanges: [{ text: model.getValue() }] });
    }
    function flush() { if (syncTimer) { clearTimeout(syncTimer); sync(); } }

    var loading = false;
    function load(code, ex) {
      loading = true;
      model.setValue(code);
      loading = false;
      showExample(ex);
      editor.setPosition({ lineNumber: 1, column: 1 });
      editor.setScrollTop(0);
      // A new text goes to the server in two steps, via an empty document.
      // In one step the server would guess the caret from the difference,
      // likely inside a word, and wait (up to 3 s) for the word to be
      // finished; after an empty document the caret is at the end.
      if (opened) {
        if (syncTimer) { clearTimeout(syncTimer); syncTimer = null; }
        version++;
        notify('textDocument/didChange', { textDocument: { uri: DOC_URI, version: version }, contentChanges: [{ text: '' }] });
        version++;
        notify('textDocument/didChange', { textDocument: { uri: DOC_URI, version: version }, contentChanges: [{ text: code }] });
      }
      setStatus('Checking…');
    }

    model.onDidChangeContent(function () {
      if (loading) return;
      if (select.value !== '') {
        showExample(null);
        setHash('');
      }
      save(model.getValue());
      if (syncTimer) clearTimeout(syncTimer);
      syncTimer = setTimeout(sync, 120);
      setStatus('Checking…');
    });

    onDiagnostics = function (list) {
      diagnostics = list;
      monaco.editor.setModelMarkers(model, 'hinmil', list.map(function (d) {
        var r = toRange(d.range);
        return {
          startLineNumber: r.startLineNumber, startColumn: r.startColumn, endLineNumber: r.endLineNumber, endColumn: Math.max(r.endColumn, r.startColumn + 1),
          message: d.message,
          severity: SEVERITIES[d.severity || 1],
          code: d.code !== undefined ? 'HM' + d.code : undefined,
          source: 'hinmil',
          tags: d.tags,
        };
      }));
      renderProblems(editor);
    };

    // --- what the editor asks the server ------------------------------
    var whenOpen = function (fn) { return function () { var args = arguments; flush(); return serverReady.then(function () { return fn.apply(null, args); }); }; };
    var docParams = function (position) { return { textDocument: { uri: DOC_URI }, position: toPosition(position) }; };

    monaco.languages.registerHoverProvider('hinmil-js', {
      provideHover: whenOpen(function (m, position) {
        return request('textDocument/hover', docParams(position)).then(function (h) {
          if (!h || !h.contents) return null;
          var parts = Array.isArray(h.contents) ? h.contents : [h.contents];
          return {
            range: h.range ? toRange(h.range) : undefined,
            contents: parts.map(function (c) { return typeof c === 'string' ? { value: c } : c.language ? { value: '```' + c.language + '\n' + c.value + '\n```' } : markdown(c); }),
          };
        });
      }),
    });

    monaco.languages.registerCompletionItemProvider('hinmil-js', {
      triggerCharacters: ['.', '{', ',', ':', '<', '"', "'"],
      provideCompletionItems: whenOpen(function (m, position, context) {
        var params = docParams(position);
        params.context = context.triggerCharacter
          ? { triggerKind: 2, triggerCharacter: context.triggerCharacter }
          : { triggerKind: 1 };
        return request('textDocument/completion', params).then(function (result) {
          var items = !result ? [] : Array.isArray(result) ? result : result.items || [];
          var word = model.getWordUntilPosition(position);
          var fallback = { startLineNumber: position.lineNumber, startColumn: word.startColumn, endLineNumber: position.lineNumber, endColumn: word.endColumn };
          return {
            incomplete: !!(result && result.isIncomplete),
            suggestions: items.map(function (item) {
              var edit = item.textEdit;
              return {
                label: item.labelDetails ? { label: item.label, detail: item.labelDetails.detail, description: item.labelDetails.description } : item.label,
                kind: monaco.languages.CompletionItemKind[COMPLETION_KINDS[item.kind || 1]] || monaco.languages.CompletionItemKind.Text,
                detail: item.detail,
                documentation: markdown(item.documentation),
                insertText: edit ? edit.newText : item.insertText || item.label,
                insertTextRules: item.insertTextFormat === 2 ? monaco.languages.CompletionItemInsertTextRule.InsertAsSnippet : undefined,
                range: edit ? toRange(edit.range || edit.replace) : fallback,
                sortText: item.sortText,
                filterText: item.filterText,
                preselect: item.preselect,
              };
            }),
          };
        });
      }),
    });

    monaco.languages.registerSignatureHelpProvider('hinmil-js', {
      signatureHelpTriggerCharacters: ['(', ','],
      signatureHelpRetriggerCharacters: [',', '[', '{'],
      provideSignatureHelp: whenOpen(function (m, position) {
        return request('textDocument/signatureHelp', docParams(position)).then(function (help) {
          if (!help || !help.signatures || help.signatures.length === 0) return null;
          return {
            value: {
              signatures: help.signatures.map(function (s) {
                return {
                  label: s.label,
                  documentation: markdown(s.documentation),
                  parameters: (s.parameters || []).map(function (p) { return { label: p.label, documentation: markdown(p.documentation) }; }),
                  activeParameter: s.activeParameter,
                };
              }),
              activeSignature: help.activeSignature || 0,
              activeParameter: help.activeParameter || 0,
            },
            dispose: function () {},
          };
        });
      }),
    });

    monaco.languages.registerDefinitionProvider('hinmil-js', {
      provideDefinition: whenOpen(function (m, position) {
        return request('textDocument/definition', docParams(position)).then(function (result) {
          var list = !result ? [] : Array.isArray(result) ? result : [result];
          return list.filter(function (l) { return (l.uri || l.targetUri) === DOC_URI; }).map(function (l) {
            return { uri: model.uri, range: toRange(l.range || l.targetSelectionRange || l.targetRange) };
          });
        });
      }),
    });

    monaco.languages.registerCodeActionProvider('hinmil-js', {
      provideCodeActions: whenOpen(function (m, range) {
        var r = fromRange(range);
        var overlapping = diagnostics.filter(function (d) {
          return !(d.range.end.line < r.start.line || d.range.start.line > r.end.line);
        });
        return request('textDocument/codeAction', { textDocument: { uri: DOC_URI }, range: r, context: { diagnostics: overlapping } }).then(function (actions) {
          return {
            actions: (actions || []).filter(function (a) { return a.edit; }).map(function (a) {
              var edits = (a.edit.changes && a.edit.changes[DOC_URI]) || [];
              (a.edit.documentChanges || []).forEach(function (dc) { if (dc.textDocument && dc.textDocument.uri === DOC_URI) edits = edits.concat(dc.edits); });
              return {
                title: a.title,
                kind: a.kind,
                isPreferred: a.isPreferred,
                edit: { edits: edits.map(function (e) { return { resource: model.uri, textEdit: { range: toRange(e.range), text: e.newText }, versionId: undefined }; }) },
              };
            }),
            dispose: function () {},
          };
        });
      }),
    });

    // --- start --------------------------------------------------------
    select.addEventListener('change', function () {
      var ex = exampleById(select.value);
      if (!ex) return;
      setHash('example=' + encodeURIComponent(ex.id));
      load(ex.code, ex);
      editor.focus();
    });

    $('share').addEventListener('click', function () {
      var ex = exampleById(select.value);
      var linkFor = ex && model.getValue() === ex.code ? Promise.resolve('example=' + encodeURIComponent(ex.id)) : encodeCode(model.getValue());
      linkFor.then(function (fragment) {
        setHash(fragment);
        var url = location.href;
        return navigator.clipboard.writeText(url).then(function () { toast('Link copied'); }, function () { toast('Link in the address bar'); });
      });
    });

    function initialCode() {
      return decodeHash().then(function (found) {
        if (found && found.example) return { code: found.example.code, example: found.example };
        if (found && found.code) return { code: found.code, example: null };
        if (saved) return { code: saved.code, example: null };
        // A #load= link opens on its first example, not on earlier own code.
        if (ownLoaded && ownLoaded.examples.length > 0) return { code: ownLoaded.examples[0].code, example: ownLoaded.examples[0] };
        return { code: examples[0] ? examples[0].code : '', example: examples[0] || null };
      });
    }

    // The examples (also those from #load=) are known once the server is ready.
    Promise.all([loaded, serverReady]).then(function (r) {
      ownLoaded = r[0].own;
      fillExamples(r[0]);
      return initialCode();
    }).then(function (first) {
      load(first.code, first.example);
      if (saved && saved.load) setHash('');
      notify('textDocument/didOpen', { textDocument: { uri: DOC_URI, languageId: 'javascript', version: version, text: model.getValue() } });
      opened = true;
      if (loadError) $('description').textContent = loadError;
      setStatus('Checking…');
      editor.focus();
    });
  });
})();
