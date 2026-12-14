// @title Constraints
// @description A constraint lists what a type must have: methods, or a choice of types. Strings, arrays and your own classes qualify by having the methods; hover over a name to see its type.

// 1. A constraint names methods, nothing more.
// ::constraint Semigroup s { s :: { concat :: s ~> s -> s } }

// combineAll works for any type with concat.
// combineAll :: Semigroup s => (s, [s]) -> s
const combineAll = (first, rest) => rest.reduce ((acc, x) => acc.concat (x), first);

// 2. Built-in types qualify: String and Array have concat.
const invoiceNo = combineAll ("INV-", ["2026", "-001"]);
// → String
const lineIds = combineAll ([1], [[2], [3]]);
// → [Number]

// 3. So does your own class, once it has the method.
class Money {
  // Money :: Number -> Money
  constructor (cents) { this.cents = cents; }

  // Money#concat :: Money ~> Money -> Money
  concat (other) { return new Money (this.cents + other.cents); }
}

const total = combineAll (new Money (1250), [new Money (499), new Money (1)]);
// → Money

// 4. A type without the method does not.
const sum = combineAll (12, [5]);
// ✗ Type 'Number' does not satisfy constraint 'Semigroup': missing method 'concat'

// 5. Inside the function only the promised methods exist.
// shout :: Semigroup s => s -> s
const shout = s => s.toUpperCase ();
// ✗ Property 'toUpperCase' does not exist on constraint 'Semigroup'

// 6. Several constraints in one signature: any container with map,
//    holding lists of anything with concat.
// ::constraint Functor f { f :: { map :: f a ~> (a -> b) -> f b } }

// totals :: (Functor f, Semigroup s) => f [s] -> f s
const totals = groups => groups.map (xs => combineAll (xs[0], xs.slice (1)));

const perCustomer = totals ([[new Money (100), new Money (250)], [new Money (75)]]);
// → [Money]
const counts = totals ([[1, 2], [3]]);
// ✗ Type 'Number' does not satisfy constraint 'Semigroup'

// 7. A constraint can build on another: a Monoid is a Semigroup
//    that also has an empty value.
// ::constraint Monoid m { m :: Semigroup, m :: { empty :: m ~> () -> m } }

// fold :: Monoid m => (m, [m]) -> m
const fold = (sample, xs) => combineAll (sample.empty (), xs);

const folded = fold (new Money (0), [new Money (5)]);
// ✗ Type 'Money' does not satisfy constraint 'Monoid': missing method 'empty'

// 8. A constraint can have several type variables, and list alternatives
//    instead of methods: a price is an amount per item, or a function of
//    the quantity (t is what that function returns).
// ::constraint Pricing t p { p :: (Number -> t) | t }

// priceFor :: Pricing Number p => (p, Number) -> Number
const priceFor = (pricing, quantity) =>
  typeof pricing === "function" ? pricing (quantity) : pricing * quantity;
// → Pricing Number p => (p, Number) -> Number

const coffee = priceFor (3.5, 2);
// → Number
const bulk = priceFor (n => n >= 10 ? 2.8 * n : 3.5 * n, 12);
const text = priceFor ("3.50", 2);
// ✗ Type 'String' does not satisfy union constraint 'Pricing'
const label = priceFor (n => "cheap", 2);
// ✗ Type 'a -> String' does not satisfy union constraint 'Pricing'
