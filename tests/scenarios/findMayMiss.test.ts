// `Array#find` / `findLast` can miss: the result is `a | Undefined`, as for
// `Map#get`.  The usual ways out narrow it, and `filter` with a presence
// check removes `Null` / `Undefined` from the element type.

import { diags } from '../helpers/infer';

const catalog = `
// Product :: { sku :: String, name :: String, price :: Number }
`;

describe('find can miss', () => {
  it('reports a field read on an unchecked find', () => {
    expect(diags(catalog + `
// priceOf :: ([Product], String) -> Number
const priceOf = (products, sku) => products.find (p => p.sku === sku).price;
`)).toContain("Property 'price' does not exist on type 'Undefined' in union 'Product | Undefined'");
  });

  it('reports it for findLast too', () => {
    expect(diags(catalog + `
// lastPrice :: [Product] -> Number
const lastPrice = products => products.findLast (p => p.price > 0).price;
`).length).toBeGreaterThan(0);
  });

  it('accepts the usual ways to handle a miss', () => {
    expect(diags(catalog + `
// priceOrZero :: ([Product], String) -> Number
const priceOrZero = (products, sku) => {
  const product = products.find (p => p.sku === sku);
  return product === undefined ? 0 : product.price;
};

// requirePrice :: ([Product], String) -> Number
const requirePrice = (products, sku) => {
  const product = products.find (p => p.sku === sku);
  if (!product) throw new Error ("Unknown product " + sku);
  return product.price;
};

// nameOf :: ([Product], String) -> String
const nameOf = (products, sku) => (products.find (p => p.sku === sku) ?? { name: "?" }).name;

// findProduct :: ([Product], String) -> Product | Undefined
const findProduct = (products, sku) => products.find (p => p.sku === sku);
`)).toEqual([]);
  });
});

describe('filter with a presence check', () => {
  it('drops Undefined after find', () => {
    expect(diags(catalog + `
// pricesOf :: ([Product], [String]) -> [Number]
const pricesOf = (products, skus) =>
  skus
    .map (sku => products.find (p => p.sku === sku))
    .filter (p => p != null)
    .map (p => p.price);
`)).toEqual([]);
  });

  it('recognises Boolean, !!x and function bodies', () => {
    expect(diags(`
// phoneLengths :: [String | Null] -> [Number]
const phoneLengths = xs => xs.filter (Boolean).map (x => x.length);

// emailLengths :: [String | Undefined] -> [Number]
const emailLengths = xs => xs.filter (x => !!x).map (x => x.length);

// nameLengths :: [String | Null] -> [Number]
const nameLengths = xs => xs.filter (function (x) { return x !== null; }).map (x => x.length);
`)).toEqual([]);
  });

  it('only removes what is checked', () => {
    expect(diags(`
// labels :: [String | Null | Undefined] -> Number
const labels = xs => xs.filter (x => x !== undefined).map (x => x.length).length;
`).some(m => m.includes("'Null'"))).toBe(true);
  });

  it('leaves other predicates alone', () => {
    expect(diags(`
// lengths :: [String | Null] -> [Number]
const lengths = xs => xs.filter (x => x !== "").map (x => x.length);
`).length).toBeGreaterThan(0);
  });
});
