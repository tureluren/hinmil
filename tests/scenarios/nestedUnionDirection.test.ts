// A value that may hold `Null` inside a list, a promise or a record field is
// not a value without it: `[String | Null]` does not fit `[String]`.  The
// check runs for arguments, annotated constants and the result of a function
// checked against its own annotation; the narrower-to-wider direction stays
// accepted, and so does a list built with `concat`.  A function passed by
// name is checked the other way round: the values the callee passes it have
// to fit its parameters.

import { diags } from '../helpers/infer';

const has = (src: string, part: string) => diags(src).some(d => d.includes(part));

describe('nested unions keep their direction', () => {
  it('reports a list of maybe-names returned as a list of names', () => {
    expect(diags(`
// presentNames :: [String | Null] -> [String]
const presentNames = names => names;
`).length).toBeGreaterThan(0);
  });

  it('reports it after a curried first argument', () => {
    expect(has(`
// firstNames :: Number -> [String | Null] -> [String]
const firstNames = n => names => names.slice (0, n);
`, "annotation expects 'Number -> [Null | String] -> [String]'")).toBe(true);
  });

  it('reports it from a block body', () => {
    expect(diags(`
// trimmed :: [String | Null] -> [String]
const trimmed = names => {
  const kept = names.map (n => n);
  return kept;
};
`).length).toBeGreaterThan(0);
  });

  it('reports a record field that may be null', () => {
    expect(diags(`
// contactOf :: { email :: String | Null } -> { email :: String }
const contactOf = customer => customer;
`).length).toBeGreaterThan(0);
  });

  it('reports a list of maybe-names passed where names are expected', () => {
    expect(diags(`
// initials :: [String] -> [String]
const initials = names => names.map (n => n.charAt (0));

// imported :: [String | Null]
const imported = ["Ada", null];

const result = initials (imported);
`).length).toBeGreaterThan(0);
  });

  it('reports an annotated constant', () => {
    expect(diags(`
// imported :: [String | Null]
const imported = ["Ada", null];

// names :: [String]
const names = imported;
`).length).toBeGreaterThan(0);
  });

  it('reports a record argument whose field may be null', () => {
    expect(diags(`
// customer :: { name :: String | Null }
const customer = { name: null };

// greet :: { name :: String } -> String
const greet = c => "Dear " + c.name;

const letter = greet (customer);
`).length).toBeGreaterThan(0);
  });

  it('accepts the narrower value where the wider one is expected', () => {
    expect(diags(`
// withGaps :: [String] -> [String | Null]
const withGaps = names => names;

// greet :: { name :: String | Null } -> String
const greet = c => c.name == null ? "Hello" : "Dear " + c.name;

const letter = greet ({ name: "Ada" });
`)).toEqual([]);
  });

  it('accepts a list padded with nulls through concat', () => {
    expect(diags(`
// recentScores :: Number | Null -> [Number | Null] -> [Number | Null]
const recentScores = latest => previous => {
  const last = previous.slice (0, 2).reverse ();
  return [latest].concat (last, Array (3 - last.length).fill (null));
};

// totals :: [Number]
const totals = [1].concat (2, [3], 4);
`)).toEqual([]);
  });

  it('reports concat that mixes in another type', () => {
    expect(diags(`
// totals :: [Number]
const totals = [1].concat (["x"]);
`).length).toBeGreaterThan(0);
  });

  it('accepts a callback whose type comes from its context', () => {
    expect(diags(`
// Order :: { id :: String, note :: String | Null }
// notesOf :: [Order] -> [String | Null]
const notesOf = orders => orders.map (o => o.note);
`)).toEqual([]);
  });
});

describe('a function passed by name takes what the callee passes', () => {
  const pricing = `
// withVat :: Number -> Number -> Number
const withVat = rate => net => net * (1 + rate / 100);

// euros :: Number -> String
const euros = amount => "€ " + amount.toFixed (2);
`;

  it('reports map over prices that may be text', () => {
    expect(has(pricing + `
const shelf = [4.99, "12.50", 89];
const tags = shelf.map (withVat (21)).map (euros);
`, "Cannot unify 'Number | String' with 'Number' ('String' does not fit)")).toBe(true);
  });

  it('reports it for an annotated list too', () => {
    expect(diags(pricing + `
// imported :: [Number | String]
const imported = [4.99, "12.50"];
const labels = imported.map (euros);
`).length).toBeGreaterThan(0);
  });

  it('accepts prices that are all numbers', () => {
    expect(diags(pricing + `
const shelf = [4.99, 12.5, 89];
const tags = shelf.map (withVat (21)).map (euros);
`)).toEqual([]);
  });

  it('accepts a function that takes the wider type', () => {
    expect(diags(`
// describe :: Number | String -> String
const describe = v => typeof v === "number" ? v.toFixed (2) : v;

const shelf = [4.99, 12.5];
const texts = shelf.map (describe);
`)).toEqual([]);
  });
});
