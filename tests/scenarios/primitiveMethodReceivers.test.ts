// A method only one built-in type has types an unannotated parameter:
// `amount.toFixed (2)` makes `amount` a Number, `s.trim ()` a String.
// Shared method names (`slice`, `includes`, `map`) keep the receiver free.

import { diags } from '../helpers/infer';

describe('methods owned by one primitive type', () => {
  it('infers a Number parameter from toFixed', () => {
    expect(diags(`
const formatPrice = (amount, currency) => currency + " " + amount.toFixed (2);

// check :: (Number, String) -> String
const check = formatPrice;
const label = formatPrice (19.5, "EUR");
`)).toEqual([]);
  });

  it('reports a String passed where toFixed needs a Number', () => {
    expect(diags(`
const formatPrice = (amount, currency) => currency + " " + amount.toFixed (2);

const broken = formatPrice ("19.5", "EUR");
`)).toContain("Type mismatch: Cannot unify 'String' with 'Number'");
  });

  it('infers a String parameter from string methods', () => {
    expect(diags(`
const slugify = title => title.trim ().toLowerCase ().replaceAll (" ", "-");
const initials = (first, last) => first.charAt (0) + last.charAt (0);

const slug = slugify ("Hello World");
const ab = initials ("Ada", "Byron");
`)).toEqual([]);
    expect(diags(`
const slugify = title => title.trim ().toLowerCase ();

const bad = slugify (42);
`).length).toBeGreaterThan(0);
  });

  it('keeps shared method names polymorphic', () => {
    expect(diags(`
const firstTwo = xs => xs.slice (0, 2);

const letters = firstTwo ("abc");
const numbers = firstTwo ([1, 2, 3]);
`)).toEqual([]);
  });

  it('leaves the receiver free when a data type has a method of the same name', () => {
    expect(diags(`
class Money {
  // Money :: Number -> Money
  constructor (cents) { this.cents = cents; }

  // Money#toFixed :: Money ~> Number -> String
  toFixed (digits) { return (this.cents / 100).toFixed (digits); }
}

const show = value => value.toFixed (2);

const a = show (new Money (1999));
const b = show (19.99);
`)).toEqual([]);
  });
});
