# Changelog

All notable changes to HinMil are listed here. The project follows
[semantic versioning](https://semver.org/).

## 0.5.1 — 2026-12-26

### Added

- Completion for the value of a JSX prop: between the quotes of `tone=""` (and
  in `tone={busy ? "" : "plain"}`) the editor lists the string literals that
  the type of the prop allows. A prop with such a type is now inserted with
  quotes.

### Fixed

- Completion of prop names stopped after an earlier prop with an element, a
  call or a function in it (`actions={<Button />}`).

## 0.5.0 — 2026-12-25

### Added

- Hover shows the comment above a declaration below its type, also for names
  imported from another file. The signature is left out of that text, and JSDoc
  tags are formatted. While VS Code's built-in JavaScript extension is active,
  JSDoc blocks are left to its own hover; see the setting
  `hinmil.hover.documentation` (`auto`, `always`, `off`).
- **Shared props in record types.** A record type takes over the fields of a
  named one with `{ ...BaseProps, tone :: String }`; its own fields win. The
  spread keeps type arguments (`{ ...Column a, sort :: a -> Number }`).
- `Partial Messages`: the record `Messages` with every field optional.
- Notes in signatures, as Haskell writes them: the text after `-- ` in a
  type comment or a `.hm` file is no part of the type.
- A field name that is no identifier can be quoted:
  `{ "aria-label" :: String | Undefined }`.
- The command-line checker has more options: `--quiet`, `--code`,
  `--ignore-code`, `--level <name>=<level>`, `--max-warnings`, `--summary`,
  `--format compact`, `--no-frame`, `--color` and `--no-color`. Options with a
  value also accept `--name=value`.

### Changed

- The command-line checker shows each problem with its source line and a
  marker below the place, in colour in a terminal, and ends with the number of
  problems per severity. `--format compact` still gives one line per problem.
- A `"hinmil"` key in `package.json` that only names `sidecars` or `globals`
  no longer hides the `hinmil.config.json` next to it, so that a library can
  configure its own check.

### Fixed

- Fewer false errors in React component code:
  - `useState (null)` leaves room for a later value of its own type, and
    `useState (() => …)` calls a lazy initializer. An unannotated argument is
    no longer taken for `Null` because an overload for `null` comes first.
  - A default in a pattern (`{ size = 20 }`) removes `Undefined` from the
    field, and a quoted key (`{ "aria-label": label }`) can be destructured.
  - `sort?.key === key` proves that `sort` is there, and `f?.()` skips a
    missing `f`.
  - A callback without parameters fits a prop that passes some
    (`onClick={close}`), also inside a list of records
    (`columns={[{ render: () => "x" }]}`).
  - `["win", "loss"]` in a prop is checked text by text against
    `["win" | "draw" | "loss"]`, and the message points at the text that is
    wrong.
  - Attributes of an HTML element may be `Undefined`, and the name of an
    element may be a variable (`const Tag = "h2"`).
- A package that keeps its signatures in its JavaScript no longer needs a `.hm`
  copy of them. Its type names are known and written out in the importing file,
  also behind `export … from` and `export *`, with `// ::types package`, and
  when they are in the package's `hinmil.globals` file. An `exports` entry with
  a TypeScript declaration file (`types`) no longer hides the JavaScript.
  `::types package` in the project's own globals file works for such a package
  as well.
- A callback in a list of records knows its parameters:
  `[{ text: row => row.nme }]` where `[Column Row]` is asked now reports that
  `nme` does not exist. The same goes for a list of functions
  (`[row => row.nme]` for `[Row -> String]`) and for a list inside an object
  (`{ columns: [{ text: row => row.nme }] }`). Outside a list this was
  reported already. This can bring up mistakes that went unnoticed before.
- `hinmil . | head` no longer ends in a stack trace.
- Published diagnostics carry the version of the document they belong to.
- `Object.entries` of an unknown value gives pairs: comparing the key with a
  text no longer makes the value a `String`.
- `String#replace` and `replaceAll` take a function, `fileURLToPath` takes a
  `URL`, and `readdirSync` takes options. `ResizeObserver`, `HTMLElement` and
  other constructors of the browser are known names.
- `Object.assign (target, undefined)` and `{ ...null }` no longer report
  "Cannot merge: … contains a non-record operand": a `Null` or `Undefined`
  source copies nothing. A source that may be missing
  (`overrides :: { surface :: String } | Undefined`) is accepted when it only
  overwrites fields the target already has.
- A function without parameters passed by name (`const all = () => true;
  keepWhere (all)`) is accepted where a callback with parameters is expected,
  like the literal `() => true` already was. Its result is still checked.
- A value with an instance-callable (a RefQL query, `SQLTag() :: p -> …`) now
  fits where an annotation expects a function: under a function signature
  (`// betsOf :: … -> …` over `const betsOf = selectBets`) and as a record field
  (`{ bets: selectBets }` for an adapter type). Calls and arguments already
  worked.

## 0.4.3 — 2026-12-17

### Added

- **`hinmil.diagnostics.untypedImports`** (default `off`): reports an import
  from a package without HM types (code 3006). Everything imported from such a
  package is `Any`, so code that uses it is not checked; the message names the
  `hm-types/` file to add types in. Works in the editor, in
  `hinmil.config.json` and in the command-line checker.

### Changed

- The extension and the npm package are now described as "Type-checking
  JavaScript with Haskell-like comments", like the README and the website.

## 0.4.2 — 2026-12-14

### Fixed

- The body of a function under a union constraint
  (`::constraint Pricing t p { p :: (Number -> t) | t }`) can now use its
  constrained parameter: inside the body `p` is the union of its
  alternatives, so `typeof pricing === "function"` narrows it. Before, any
  use gave "has type '(Number, Number) -> Number' but annotation expects
  '(p, Number) -> Number'". Callers are still checked against the
  alternatives, and the hover keeps the constraint.

### Added

- Playground: a "Constraints" example, from a single method constraint to
  constraints with several type variables.

## 0.4.1 — 2026-12-14

### Added

- **Playground** (<https://tureluren.github.io/hinmil/playground/>): try
  HinMil in the browser, nothing to install. The language server runs in a
  web worker on an in-memory file system, so errors, hover types,
  completion, signature help and quick fixes are the same as in VS Code.
  Comes with the examples from the website and share links that carry the
  code in the URL. Built with `npm run build:playground`.
- **Playground links for packages:** `#load=<url>` loads examples and
  the files they need (a package's `package.json` and `.hm` sidecars)
  from a JSON file, so a library can offer a ready-made playground. See
  "A playground link for your package" in the README.

### Changed

- A string literal that is not one of a union's string literals now names
  the allowed strings and the closest one, instead of printing the whole
  union: `Type mismatch: 'paidd' is not one of 'draft', 'paid', 'sent'
  (did you mean 'paid'?)`. Other members of the union are left out, so a
  typo in a query builder's column list no longer prints every relation
  and filter type the selector accepts. Also for record fields, JSX
  attributes and list elements.

### Fixed

- Calling a value of a type with an instance-callable (`QueryTag() :: p ->
  Promise e [o]`) without arguments used the type's constructor signature
  instead: `readAll ().then (…)` gave "Property 'then' does not exist on
  type QueryTag Undefined Undefined". It now uses the instance-callable,
  like a call with arguments.

## 0.4.0 — 2026-12-11

### Fixed

- Typed arrays (`Float64Array`, `Uint8Array`, …) now have `reduce`,
  `reduceRight`, `some`, `every`, `find`, `findIndex` and `sort`, and the
  callbacks of `map`, `forEach` and `filter` also get the index and the
  array, as on `Array`. `xs.reduce ((a, x) => a + x, 0)` on a
  `Float64Array` reported "Property 'reduce' does not exist".
- The fields an open record lists are now required at a call:
  `sendInvoice ({ name: "Acme" })` with
  `sendInvoice :: { email :: String, ...rest } -> String` reports
  "Missing required field 'email'". Only closed records were checked.
  Fields that come from a label (`prop :: k -> { [k] :: a, ...r } -> Maybe a`)
  stay optional, and a destructured parameter with a default
  (`({ size = 20 }) => …`) is now `Number | Undefined` for the caller.
- `return somePromise` in an `async` function no longer reports a mismatch:
  the promise is resolved, as in JavaScript (`return res.json ()` in a
  function annotated `-> Promise Error User`).
- A union nested in a list, a promise or a record field now keeps its
  direction: `[String | Null]` no longer passes for `[String]`, and
  `{ email :: String | Null }` not for `{ email :: String }`. This is checked
  for arguments, annotated constants and the result of a function checked
  against its own annotation (`names => names` annotated
  `[String | Null] -> [String]` passed). The other direction stays accepted.
- A function passed by name now has to take what the callee passes it:
  `shelf.map (withVat (21))` with `shelf :: [Number | String]` and
  `withVat :: Number -> Number -> Number` reports that `String` does not fit
  `Number`. Inline arrow functions take the slot's types, as before.
- Optional chaining narrows: `products.find (…)?.price ?? 0` no longer
  reports a field read on `Undefined`. `a?.b` reads `b` on the part of `a`
  that is there, and the whole chain may be `Undefined` (it short-circuits),
  so `?.price` alone is `Number | Undefined`.
- A mismatch on a curried function now shows the whole signature with only
  the result replaced (`Number -> [Order] -> [Null | String]`), not the
  first parameter followed by the full result.

### Changed

- `Array#concat` takes any number of arguments, lists or single values:
  `[1].concat (2, [3], 4)` is `[Number]`.

- `Array#find` and `findLast` return `a | Undefined`, like `Map#get`: no
  element may match. Narrow with `=== undefined`, `?? fallback` or a guard,
  or state it with an annotation on a `const`. `filter` with a presence
  check (`x => x != null`, `x !== undefined`, `Boolean`, `x => !!x`) removes
  `Null` / `Undefined` from the element type.
- A method only one built-in type has now types an unannotated parameter:
  `amount => amount.toFixed (2)` takes a `Number`, `s => s.trim ()` a
  `String` (`toFixed`, `toPrecision`, `toExponential`, and string-only
  methods such as `toUpperCase`, `trim`, `padStart`, `startsWith`,
  `replaceAll`). Shared names (`slice`, `includes`) stay polymorphic.

## 0.3.0 — 2026-11-28

### Added

- The npm package has a second command, `hinmil-lsp`, that starts the
  language server (`hinmil-lsp --stdio`), so editors other than VS Code
  (Neovim, Helix, Vim, Emacs, Zed, …) can use HinMil through their LSP
  client. The README has a section "Other editors" with setups.

### Fixed

- A conditional that picks a default object or a typed record now has the
  wider record type. With `queue.retry :: { attempts :: Number | Undefined } | Null`,
  `const retry = queue.retry == null ? { attempts: undefined } : queue.retry`
  took the literal's `{ attempts :: Undefined }`, so
  `retry.attempts == null ? 3 : retry.attempts` lost the `Number` and a
  correct annotation was rejected. A filled-in default
  (`{ attempts: 3 }`) also hid the optional field. Each field is now the
  union of both branches, nested records field by field.
- A null check on a nested field narrows that field in a conditional.
  `settings.retry.backoffMs == null ? 1000 : settings.retry.backoffMs` was
  still `Number | Undefined`; only `settings.backoffMs` narrowed. Every
  record on the path is rebuilt, so a sibling field keeps its own type.

## 0.2.2 — 2026-11-26

### Fixed

- A wrong annotation on a value that reads a member of a callback parameter
  is now reported. `// xs :: [String]` above
  `const xs = map ((s) => s.length) (["Ada"])` (with
  `map :: Functor f => (a -> b) -> f a -> f b`) was accepted; it now gives
  "Cannot unify 'Number' with 'String'" at `length`. The same holds for an
  immediately applied callback and a later call that expects another type.

## 0.2.1 — 2026-11-26

### Fixed

- Hovers and messages show a fresh row as `...r` (then `r1`, `r2`) instead
  of an internal name such as `...r246`.
- Two field accessors in one pipeline
  (`pipe (filter (propEq (false, "paid")), map (prop ("total")))`) no longer
  report "Cannot unify 'total' with 'paid'": when both records are open, a
  label that is not known yet is no longer guessed from the other record's
  fields.

### Documentation

- HinMil is on Open VSX (VSCodium, Cursor, Windsurf): a badge and a note
  under Getting Started.

## 0.2.0 — 2026-11-25

### Type checking

- `::curried` in `.hm` files: directly above a declaration, it lets that
  function accept its arguments in any grouping (`map (f, xs)`,
  `map (f) (xs)`), as in Ramda.  Misplaced, it is reported as a warning.
  The example project has a `hm-types/ramda.hm` built with it.  In a
  JavaScript file `::curried` is reported (HM5002): there the code shows
  whether a function is curried.
- A curry helper declared in a `.hm` file (`curry :: ((a, b, ...) -> z) ->
  a -> b -> ... -> z`) is recognised as in JavaScript, also through a
  namespace import (`R.curry (…)`).  An annotated function built with it
  (`// add :: Number -> Number -> Number` above `curry (…)`) no longer
  rejects `add (1, 2)`.
- The placeholder: an argument of type `Placeholder` (`subtract (__, 10)`)
  leaves its parameter open.
- `import * as ns`: every `ns.f` is instantiated afresh. A first use of a
  polymorphic export no longer fixes its type for the rest of the file.
- HM6001 (missing annotation) is no longer reported for a point-free
  binding (`const total = pipe (map (prop ("total")), sum)`).  A call that
  wraps one function literal (`curry ((a, b) => …)`) is still asked.
- Reading a field outside an open record adds it to the row while the row
  is still free (a callback next to `prop ("paid")`). A function checked
  against its own annotation keeps its rows fixed.

### Documentation

- README: a "Why HinMil?" section comparing HinMil with TypeScript, JSDoc +
  `checkJs` and Flow, including its limitations.
- README: an animated demo of a type error, its hover and the fix.
- README: a link to the example project, hinmil-example.
- More search keywords and a clearer description on npm and the Marketplace.

### Project

- CONTRIBUTING.md, issue forms for bugs and feature requests, and a pull
  request template.
- Continuous integration: build and tests on Node 18, 20 and 22 for every
  push and pull request.

## 0.1.0 — first release

HinMil type-checks plain JavaScript with Hindley-Milner inference. Types are
written as signatures in ordinary comments (`// add :: (Number, Number) -> Number`);
the files stay plain JavaScript, without a build step.

### VS Code extension

- Diagnostics while you type, with codes (`HM1001`…) and configurable severities.
- Hover with inferred types, completion (including auto-imports), signature
  help, go to definition, find references, rename, document symbols and quick
  fixes.
- Syntax highlighting for annotations in comments and for `.hm` type files.
- Works alongside VS Code's built-in TypeScript extension, or without it.
- Project configuration in `hinmil.config.json`, `hinmil.config.js` or a
  `"hinmil"` key in `package.json`, per folder in a monorepo and per folder in
  a multi-root workspace.

### Command-line checker

- `npx hinmil .` checks a project in CI, with `stylish` or `json` output and
  exit codes for errors (`1`) and failures (`2`).
- Uses the same configuration, inference and diagnostics as the extension.

### Type system

- Records with row polymorphism, tuples, sum types, type classes with
  constraints, higher-kinded types, currying, overloading and narrowing.
- Type information for npm packages through `.hm` sidecar files or inline
  `::` annotations, and built-in types for JavaScript, the DOM, React and
  the Node.js core modules.

See the [README](README.md) for the full documentation.
