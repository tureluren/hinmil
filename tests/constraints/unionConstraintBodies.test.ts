// The body of a function under a union constraint.
//
// `::constraint Pricing t p { p :: (Number -> t) | t }` says a `p` is a
// function of the quantity or a plain amount.  Callers are checked against
// the alternatives ("does not satisfy union constraint 'Pricing'"); inside
// the body a `p` is one of them, so `typeof pricing === "function"`
// narrows it.  The body used to see `p` as an opaque variable: any use of
// it gave "has type '(Number, Number) -> Number' but annotation expects
// '(p, Number) -> Number'".

import { InferenceEngine } from '../../src/infer';
import { resetTypeVarCounter } from '../../src/hm/types';

beforeEach(() => resetTypeVarCounter());

function errors(src: string): string[] {
  return new InferenceEngine().infer(src).diagnostics
    .filter(d => d.severity !== 3)
    .map(d => d.message);
}

const PRICING = `
// A price is a fixed amount per item, or a function of the quantity.
// ::constraint Pricing t p { p :: (Number -> t) | t }
`;

describe('a function body under a union constraint', () => {
  test('narrowing the constrained parameter checks out (const arrow)', () => {
    expect(errors(PRICING + `
// priceFor :: Pricing Number p => (p, Number) -> Number
const priceFor = (pricing, quantity) =>
  typeof pricing === "function" ? pricing (quantity) : pricing * quantity;

const coffee = priceFor (3.5, 2);
const bulk = priceFor (n => n >= 10 ? 2.8 * n : 3.5 * n, 12);
`)).toEqual([]);
  });

  test('the same as a function declaration', () => {
    expect(errors(PRICING + `
// priceFor :: Pricing Number p => (p, Number) -> Number
function priceFor (pricing, quantity) {
  if (typeof pricing === "function") return pricing (quantity);
  return pricing * quantity;
}

const coffee = priceFor (3.5, 2);
`)).toEqual([]);
  });

  test('callers are still checked against the alternatives', () => {
    expect(errors(PRICING + `
// priceFor :: Pricing Number p => (p, Number) -> Number
const priceFor = (pricing, quantity) =>
  typeof pricing === "function" ? pricing (quantity) : pricing * quantity;

const text = priceFor ("3.50", 2);
const label = priceFor (n => "cheap", 2);
`)).toEqual([
      "Type 'String' does not satisfy union constraint 'Pricing'",
      "Type 'a -> String' does not satisfy union constraint 'Pricing'",
    ]);
  });

  test('a body that returns the wrong type is still an error', () => {
    expect(errors(PRICING + `
// priceLabel :: Pricing Number p => (p, Number) -> String
const priceLabel = (pricing, quantity) =>
  typeof pricing === "function" ? pricing (quantity) : pricing * quantity;
`)).toEqual([expect.stringMatching(/^Type mismatch: 'priceLabel' has type .* but annotation expects .*-> String'$/)]);
  });

  test("one constrained variable inside another one's alternatives", () => {
    expect(errors(`
// A list by position, or a Map by key.
// ::constraint Keyed c k v { c :: [v] | Map k v, k :: Number | String }

// lookup :: Keyed c k v => (c, k) -> v | Undefined
const lookup = (collection, key) =>
  Array.isArray (collection) ? collection[key] : collection.get (key);

const second = lookup (["Ada", "Alan"], 1);
const rate = lookup (new Map ([["BE", 21]]), "BE");
const badKey = lookup (["Ada"], true);
`)).toEqual(["Type 'Boolean' does not satisfy union constraint 'Keyed'"]);
  });

  test('the inline form (A | B) v => as well', () => {
    expect(errors(`
// priceFor :: ((Number -> Number) | Number) p => (p, Number) -> Number
const priceFor = (pricing, quantity) =>
  typeof pricing === "function" ? pricing (quantity) : pricing * quantity;

const coffee = priceFor (3.5, 2);
`)).toEqual([]);
  });
});
