// Optional chaining on a value that may be missing: `a?.b` reads the
// property on the value that is there, and the whole chain may be
// `Undefined` (it short-circuits).  A fallback (`?? 0`) removes it again.

import { diags } from '../helpers/infer';

const catalog = `
// Product :: { sku :: String, name :: String, price :: Number }
`;

describe('optional chaining', () => {
  it('accepts ?. with a fallback on a lookup that can miss', () => {
    expect(diags(catalog + `
// priceOf :: ([Product], String) -> Number
const priceOf = (products, sku) => products.find (p => p.sku === sku)?.price ?? 0;
`)).toEqual([]);
  });

  it('keeps Undefined in the result without a fallback', () => {
    expect(diags(catalog + `
// priceOf :: ([Product], String) -> Number
const priceOf = (products, sku) => products.find (p => p.sku === sku)?.price;
`).join('\n')).toMatch(/Number \| Undefined/);
  });

  it('short-circuits the rest of the chain', () => {
    expect(diags(catalog + `
// nameLength :: ([Product], String) -> Number
const nameLength = (products, sku) => products.find (p => p.sku === sku)?.name.length ?? 0;
`)).toEqual([]);
  });

  it('still reports a field the value does not have', () => {
    expect(diags(catalog + `
// priceOf :: ([Product], String) -> Number
const priceOf = (products, sku) => products.find (p => p.sku === sku)?.prise ?? 0;
`).join('\n')).toMatch(/Property 'prise' does not exist on type 'Product'/);
  });

  it('works on a nullable field', () => {
    expect(diags(`
// Customer :: { name :: String, address :: { city :: String } | Null }

// cityOf :: Customer -> String
const cityOf = customer => customer.address?.city ?? "unknown";
`)).toEqual([]);
  });

  it('reports a plain . on a value that can miss', () => {
    expect(diags(catalog + `
// priceOf :: ([Product], String) -> Number
const priceOf = (products, sku) => products.find (p => p.sku === sku).price;
`).join('\n')).toMatch(/does not exist on type 'Undefined'/);
  });
});
