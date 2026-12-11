// `return p` in an async function resolves the promise: the caller gets
// `Promise e a`, not `Promise e (Promise e a)`.  Returning a promise without
// `await` is ordinary JavaScript (`return res.json ()`).

import { diags } from '../helpers/infer';

const api = `
// Invoice :: { id :: Number, total :: Number, paid :: Boolean }

// getJson :: String -> Promise Error a
const getJson = async url => {
  const res = await fetch (url);
  return res.json ();
};

// fetchInvoice :: Number -> Promise Error Invoice
const fetchInvoice = async id => {
  const res = await fetch ("/api/invoices/" + id);
  return res.json ();
};
`;

describe('async functions that return a promise', () => {
  it('accepts a returned promise in a block body', () => {
    expect(diags(api)).toEqual([]);
  });

  it('accepts a returned promise in an expression body', () => {
    expect(diags(api + `
// reload :: Number -> Promise Error Invoice
const reload = async id => fetchInvoice (id);
`)).toEqual([]);
  });

  it('accepts promises and plain values mixed in one function', () => {
    expect(diags(api + `
// totalOf :: Number -> Promise Error Number
const totalOf = async id => {
  if (id === 0) return 0;
  const invoice = await fetchInvoice (id);
  return invoice.total;
};

// cachedInvoice :: (Invoice | Null, Number) -> Promise Error Invoice
async function cachedInvoice (cached, id) {
  if (cached !== null) return cached;
  return fetchInvoice (id);
}
`)).toEqual([]);
  });

  it('infers the awaited type without an annotation', () => {
    expect(diags(api + `
const reload = async id => fetchInvoice (id);

// check :: Number -> Promise e Invoice
const check = reload;
`)).toEqual([]);
  });

  it('still reports a returned promise of the wrong type', () => {
    expect(diags(api + `
// label :: Number -> Promise Error String
const label = async id => fetchInvoice (id);
`).some(m => m.includes("Cannot unify 'Invoice' with 'String'"))).toBe(true);
  });

  it('still reports a wrong nested return', () => {
    expect(diags(api + `
// paidTotal :: Number -> Promise Error Number
const paidTotal = async id => {
  const invoice = await fetchInvoice (id);
  if (!invoice.paid) return "unpaid";
  return invoice.total;
};
`).length).toBeGreaterThan(0);
  });

  it('keeps the promise of a plain function nested in an async one', () => {
    expect(diags(api + `
// totals :: [Number] -> Promise Error [Number]
const totals = async ids => {
  // load :: Number -> Promise Error Invoice
  const load = id => fetchInvoice (id);
  const invoices = await Promise.all (ids.map (load));
  return invoices.map (i => i.total);
};
`)).toEqual([]);
  });

  it('keeps a plain function returning a promise as it was', () => {
    expect(diags(api + `
// reload :: Number -> Promise Error Invoice
const reload = id => fetchInvoice (id);

// wrong :: Number -> Invoice
const wrong = id => fetchInvoice (id);
`).length).toBeGreaterThan(0);
  });
});
