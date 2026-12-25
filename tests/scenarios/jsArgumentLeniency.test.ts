// Two things plain JavaScript allows, met in a test suite (a fixture
// builder and a filter passed by name):
//   - `Object.assign (target, undefined)` and `{ ...null }` copy nothing, so a
//     `Null` / `Undefined` operand drops out of the merge instead of being
//     reported as a non-record operand;
//   - a function that takes no parameters (`const all = () => true`) may be
//     passed by name where a callback with parameters is expected, exactly
//     like the literal `() => true` already could.  Its result is still
//     checked.

import * as fs from 'fs';
import * as path from 'path';
import { runCli } from '../../src/cli';

const ROOT = '/tmp/hm-scenarios-js-argument-leniency';

function lint(name: string, body: string): string[] {
  const rel = `${name}.js`;
  fs.writeFileSync(path.join(ROOT, rel), body);
  let stdout = '';
  runCli([rel, '--format', 'compact'], { cwd: ROOT, stdout: (t) => { stdout += t; }, stderr: () => {} });
  return stdout.split('\n')
    .filter((l) => / error /.test(l))
    .map((l) => l.replace(/^\S+?:(\d+):\d+ error /, '$1 '));
}

beforeAll(() => {
  fs.rmSync(ROOT, { recursive: true, force: true });
  fs.mkdirSync(ROOT, { recursive: true });
  fs.writeFileSync(path.join(ROOT, 'package.json'), '{ "name": "js-argument-leniency" }');
  fs.writeFileSync(path.join(ROOT, 'hinmil.config.json'), '{ "settings": { "diagnostics": { "missingSignatures": "off" } } }');
});

test('a fixture builder whose overrides may be left out', () => {
  expect(lint('fixture', `
// Match :: { id :: Number, surface :: String, bestOf :: Number }

// match :: (Number, { surface :: String } | Undefined) -> Match
const match = (id, overrides) => Object.assign ({ id, surface: "hard", bestOf: 3 }, overrides);

const plain = match (1, undefined);
const clay = match (2, { surface: "clay" });
const label = plain.surface.toUpperCase () + clay.bestOf.toFixed (0);
`)).toEqual([]);
});

test('a maybe-missing operand that would add a field is still reported', () => {
  expect(lint('adds', `
// extend :: { extra :: Number } | Undefined -> { id :: Number, extra :: Number }
const extend = more => Object.assign ({ id: 1 }, more);
`)).toEqual([
    "3 HM1001 Cannot merge: 'Merge { id :: Number } ({ extra :: Number } | Undefined)' contains a non-record operand",
  ]);
});

test('null and undefined sources copy nothing; the other operands still merge', () => {
  expect(lint('sources', `
// Row :: { a :: Number, b :: String }

// row :: Row
const row = Object.assign ({ a: 1 }, undefined, null, { b: "x" });

// spread :: { c :: Number }
const spread = { ...undefined, c: 1 };

const typo = row.c;
`)).toEqual([
    "10 HM1005 Property 'c' does not exist on type 'Row'",
  ]);
});

test('a parameterless function passed by name to a callback slot', () => {
  expect(lint('callback', `
// keepWhere :: (Number -> Boolean) -> [Number] -> [Number]
const keepWhere = keep => xs => xs.filter (x => keep (x));

const all = () => true;
const kept = keepWhere (all) ([1, 2]);

const label = () => "no";
const wrong = keepWhere (label) ([1]);
`)).toEqual([
    "9 HM1001 Type mismatch: Cannot unify 'String' with 'Boolean'",
  ]);
});
