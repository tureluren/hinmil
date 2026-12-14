// Small highlighter for the code samples on this page: plain JavaScript plus
// HinMil signatures inside comments, coloured the way the VS Code extension
// colours them. Trailing "// → T" shows an inferred type, "// ✗ …" an error,
// and data-error-text on a <pre> underlines that code.
(function () {
  var KEYWORDS = /^(const|let|var|function|class|new|this|typeof|extends|null|undefined|true|false|async)$/;
  var CONTROL = /^(return|if|else|import|from|export|default|await)$/;

  function esc(s) {
    return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }
  function span(cls, s) { return '<span class="' + cls + '">' + esc(s) + '</span>'; }

  // A type expression: arrows, constructors, type variables, record fields.
  function type(src) {
    var out = '', m, re = /(\s+)|(::|->|~>|=>|\.\.\.|\|)|([A-Z][\w]*)|([a-z_$][\w$]*)(?=\s*::)|([a-z_$][\w$]*)|('[^']*')|([{}\[\](),])|(.)/g;
    while ((m = re.exec(src))) {
      if (m[1]) out += m[1];
      else if (m[2]) out += span('t-op', m[2]);
      else if (m[3]) out += span('t-con', m[3]);
      else if (m[4]) out += span('t-field', m[4]);
      else if (m[5]) out += span('t-var', m[5]);
      else if (m[6]) out += span('t-str', m[6]);
      else if (m[7]) out += span('t-punc', m[7]);
      else out += esc(m[8]);
    }
    return out;
  }

  function comment(text) {
    var body = text.slice(2), m;
    if ((m = /^(\s*)(✗.*)$/.exec(body))) return span('t-slash', '//') + m[1] + span('t-err', m[2]);
    if ((m = /^(\s*)(→)(.*)$/.exec(body))) return '<span class="t-hint">' + span('t-slash', '//') + m[1] + span('t-op', m[2]) + type(m[3]) + '</span>';
    if ((m = /^(\s*)(::[\w-]+)(.*)$/.exec(body))) return span('t-slash', '//') + m[1] + span('t-dir', m[2]) + type(m[3]);
    if ((m = /^(\s*)([\w$]+(?:#[\w$]+)?)(\s*)(::)(.*)$/.exec(body)))
      return span('t-slash', '//') + m[1] + span('t-name', m[2]) + m[3] + span('t-op', m[4]) + type(m[5]);
    return span('c', text);
  }

  function js(src) {
    var out = '', m, prev = '';
    var re = /(\s+)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|`(?:[^`\\]|\\.)*`)|(\d+(?:\.\d+)?)|(=>|===|>=|<=|&&|\|\||\.\.\.|[-+*\/=<>!?:])|([A-Za-z_$][\w$]*)|(.)/g;
    while ((m = re.exec(src))) {
      if (m[1]) { out += m[1]; continue; }
      if (m[2]) out += span('s', m[2]);
      else if (m[3]) out += span('n', m[3]);
      else if (m[4]) out += span('op', m[4]);
      else if (m[5]) {
        var w = m[5], rest = src.slice(re.lastIndex);
        if (KEYWORDS.test(w)) out += span('k', w);
        else if (CONTROL.test(w)) out += span('kc', w);
        else if (prev === '.') out += span('p', w);
        else if (/^[A-Z]/.test(w)) out += span('t-con', w);
        else if (/^\s*=\s*(\(|[\w$]+\s*=>|async)/.test(rest) || /^\s*\(/.test(rest)) out += span('f', w);
        else out += span('v', w);
      } else out += esc(m[6]);
      prev = m[0];
    }
    return out;
  }

  function line(l) {
    // find a // that is not inside a string
    var q = null;
    for (var i = 0; i < l.length; i++) {
      var ch = l[i];
      if (q) { if (ch === '\\') i++; else if (ch === q) q = null; }
      else if (ch === '"' || ch === "'" || ch === '`') q = ch;
      else if (ch === '/' && l[i + 1] === '/') return js(l.slice(0, i)) + comment(l.slice(i));
    }
    return js(l);
  }

  // data-error-text on the <pre>: that code gets a squiggle, as in the editor.
  function withSquiggle(l, text) {
    var at = text ? l.indexOf(text) : -1;
    if (at < 0) return line(l);
    return js(l.slice(0, at)) + '<span class="squiggle">' + js(text) + '</span>' + line(l.slice(at + text.length));
  }

  var blocks = document.querySelectorAll('pre.code code');
  for (var b = 0; b < blocks.length; b++) {
    var el = blocks[b];
    if (el.parentNode.classList.contains('plain')) continue;
    var errorText = el.parentNode.getAttribute('data-error-text');
    el.innerHTML = el.textContent.split('\n').map(function (l) { return withSquiggle(l, errorText); }).join('\n');
  }

  // Example tabs
  var tabs = document.querySelectorAll('.ex-tabs button');
  for (var t = 0; t < tabs.length; t++) {
    tabs[t].addEventListener('click', function () {
      var id = this.getAttribute('data-ex');
      document.querySelectorAll('.ex-tabs button').forEach(function (x) { x.setAttribute('aria-selected', x === this); }, this);
      document.querySelectorAll('.ex-panel').forEach(function (p) { p.hidden = p.id !== id; });
      var open = document.getElementById('ex-open');
      if (open) open.href = 'playground/#example=' + id.replace(/^ex-/, '');
    });
  }
  document.documentElement.classList.add('js');
})();
