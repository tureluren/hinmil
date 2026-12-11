// The fields an open record lists are required: `{ email :: String, ...r }`
// accepts a customer with any extra fields, but not one without an email.
// Fields with a default in a destructured parameter stay optional.

import { diags } from '../helpers/infer';

const missing = (src: string): string[] => diags(src).filter(m => m.startsWith('Missing required field'));

describe('open records: listed fields are required', () => {
  const mailer = `
// sendInvoice :: { email :: String, name :: String, ...r } -> String
const sendInvoice = customer => "To: " + customer.name + " <" + customer.email + ">";
`;

  it('accepts a record with extra fields', () => {
    expect(diags(mailer + `
const sent = sendInvoice ({ email: "info@acme.test", name: "Acme", vatNumber: "BE0123" });
`)).toEqual([]);
  });

  it('reports a listed field the argument lacks', () => {
    expect(missing(mailer + `
const sent = sendInvoice ({ name: "Acme" });
`)).toEqual([
      "Missing required field 'email' on argument; expected '{ email :: String, name :: String, ...r }'",
    ]);
  });

  it('reports every missing field', () => {
    expect(missing(mailer + `
const sent = sendInvoice ({ vatNumber: "BE0123" });
`)).toHaveLength(1);
    expect(missing(mailer + `
const sent = sendInvoice ({ vatNumber: "BE0123" });
`)[0]).toContain("'email', 'name'");
  });

  it('treats a T | Undefined field as optional', () => {
    expect(diags(`
// formatAddress :: { street :: String, box :: String | Undefined, ...r } -> String
const formatAddress = a => a.box === undefined ? a.street : a.street + " bus " + a.box;

const home = formatAddress ({ street: "Kerkstraat 1", city: "Gent" });
`)).toEqual([]);
  });

  it('checks a curried call with an open record', () => {
    expect(missing(`
// discountFor :: Number -> { total :: Number, ...r } -> Number
const discountFor = pct => order => order.total * pct / 100;

const ok = discountFor (10) ({ total: 80, paid: false });
const bad = discountFor (10) ({ paid: false });
`)).toEqual([
      "Missing required field 'total' on argument; expected '{ total :: Number, ...r }'",
    ]);
  });

  it('leaves a non-literal argument of unknown shape alone', () => {
    expect(diags(mailer + `
const sendAll = customers => customers.map (c => sendInvoice (c));
`)).toEqual([]);
  });
});

describe('destructured parameters with defaults', () => {
  it('lets the caller leave out a defaulted field', () => {
    expect(diags(`
const greet = ({ name = "there", greeting = "Hello" }) => greeting + ", " + name;

const a = greet ({});
const b = greet ({ name: "Ada" });
`)).toEqual([]);
  });

  it('still requires the fields without a default', () => {
    expect(missing(`
const pageOf = ({ items, size = 20 }) => items.slice (0, size);

const ok = pageOf ({ items: [1, 2, 3] });
const bad = pageOf ({ size: 10 });
`)).toHaveLength(1);
  });

  it('still checks the type of a defaulted field that is given', () => {
    expect(diags(`
const greet = ({ name = "there" }) => "Hello, " + name;

const a = greet ({ name: 42 });
`).length).toBeGreaterThan(0);
  });

  it('keeps the local binding without Undefined', () => {
    expect(diags(`
const shout = ({ text = "hey" }) => text.toUpperCase ();
`)).toEqual([]);
  });
});

describe('label fields stay lenient', () => {
  it('lets a safe lookup receive a record without the field', () => {
    expect(diags(`
// Maybe :: Just a | Nothing
// Just :: a -> Maybe a
const Just = value => ({ tag: "Just", value });
// Nothing :: Maybe a
const Nothing = { tag: "Nothing" };

// propOr :: a -> k -> { [k] :: a, ...r } -> a
const propOr = fallback => key => obj => obj[key] === undefined ? fallback : obj[key];

const city = propOr ("unknown") ("city") ({ name: "Acme" });
`)).toEqual([]);
  });

  it('still checks the listed fields next to a label field', () => {
    expect(missing(`
// pluckWithId :: k -> { id :: Number, [k] :: a, ...r } -> [Number, a]
const pluckWithId = key => obj => [obj.id, obj[key]];

const ok = pluckWithId ("name") ({ id: 1, name: "Ada" });
const bad = pluckWithId ("name") ({ name: "Ada" });
`)).toHaveLength(1);
  });
});
