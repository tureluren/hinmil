// A value whose type declares an instance-callable (`SQLTag() :: p -> …`, a
// query of a query builder) is a function.  It could already be called and
// passed as an argument; now it also fits a function where an annotation
// expects one: the whole value, or a field of a record (an adapter object
// `{ bets: selectBets }`).  A callable form that does not fit is still
// reported.

import * as fs from 'fs';
import * as path from 'path';
import { runCli } from '../../src/cli';

const ROOT = '/tmp/hm-scenarios-callable-values';

const PRELUDE = `// Query :: String -> Query
const Query = sql => ({ sql });
// Query() :: { id :: Number } -> Promise Error [String]

// selectBets :: Query
const selectBets = Query ("select …");
`;

function lint(name: string, body: string): string[] {
  const rel = `${name}.js`;
  fs.writeFileSync(path.join(ROOT, rel), PRELUDE + body);
  let stdout = '';
  runCli([rel, '--format', 'compact'], { cwd: ROOT, stdout: (t) => { stdout += t; }, stderr: () => {} });
  const offset = PRELUDE.split('\n').length - 1;
  return stdout.split('\n')
    .filter((l) => / error /.test(l))
    .map((l) => l.replace(/^\S+?:(\d+):\d+ error /, (_m, line) => `${Number(line) - offset} `));
}

beforeAll(() => {
  fs.rmSync(ROOT, { recursive: true, force: true });
  fs.mkdirSync(ROOT, { recursive: true });
  fs.writeFileSync(path.join(ROOT, 'package.json'), '{ "name": "callable-values" }');
  fs.writeFileSync(path.join(ROOT, 'hinmil.config.json'), '{ "settings": { "diagnostics": { "missingSignatures": "off" } } }');
});

test('a query as a field of an adapter record', () => {
  expect(lint('adapter', `
// Adapter :: { name :: String, bets :: { id :: Number } -> Promise Error [String] }

// football :: Adapter
const football = { name: "football", bets: selectBets };
`)).toEqual([]);
});

test('a query bound under a function signature', () => {
  expect(lint('alias', `
// betsOf :: { id :: Number } -> Promise Error [String]
const betsOf = selectBets;
`)).toEqual([]);
});

test('a query whose callable form does not fit is still reported', () => {
  expect(lint('wrong', `
// Adapter :: { name :: String, bets :: String -> Promise Error [String] }

// broken :: Adapter
const broken = { name: "broken", bets: selectBets };
`)).toEqual([
    "5 HM1003 Type mismatch: 'broken' has type '{ name :: String, bets :: Query }' but annotation expects 'Adapter'",
  ]);
});
