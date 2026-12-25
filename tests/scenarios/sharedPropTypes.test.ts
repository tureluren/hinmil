// ============================================================================
// A component library that documents its props in signatures: shared props in
// one record that others spread, `-- notes` per field, attribute names with a
// hyphen, and `Partial` for overrides.
// ============================================================================

import { InferenceEngine } from '../../src/infer';
import { resetTypeVarCounter } from '../../src/hm/types';

beforeEach(() => resetTypeVarCounter());

const messages = (source: string): string[] =>
  new InferenceEngine().infer(source).diagnostics.filter(d => d.severity !== 3).map(d => d.message);

const PROPS = `
// BaseProps :: {
//   id :: String | Undefined, -- for a label or a test
//   "aria-label" :: String | Undefined -- what a screen reader says
// }

// -- A field with a border.
// FieldProps :: {
//   ...BaseProps,
//   tone :: 'calm' | 'loud' | Undefined, -- colour of the border
//   width :: Number -- in columns, so {2} is half -- of four
// }

// labelOf :: FieldProps -> String | Undefined
const labelOf = props => props["aria-label"];
`;

describe('shared prop types', () => {
  test('a spread record brings its fields along, and notes are no part of the type', () => {
    expect(messages(`${PROPS}
labelOf ({ id: "name", "aria-label": "Name", tone: "calm", width: 2 });
labelOf ({ width: 2 });
`)).toEqual([]);
  });

  test('fields from the spread and own fields are both checked', () => {
    const found = messages(`${PROPS}
labelOf ({ id: 3, width: 2 });
labelOf ({ tone: "lout", width: 2 });
labelOf ({ "aria-lable": "Name", width: 2 });
`);
    expect(found).toHaveLength(3);
    expect(found[0]).toMatch(/String \| Undefined.*Number|Number.*String \| Undefined/);
    expect(found[1]).toMatch(/'lout' is not one of/);
    expect(found[2]).toMatch(/Unknown field 'aria-lable'.*did you mean 'aria-label'/);
  });

  test('an own field replaces the one of the spread record', () => {
    expect(messages(`
// Base :: { size :: Number, name :: String }
// Named :: { ...Base, size :: String }

// sizeOf :: Named -> String
const sizeOf = named => named.size;
`)).toEqual([]);
  });

  test('a spread keeps the type arguments of a generic record', () => {
    const source = (pick: string) => `
// Column :: { title :: String, value :: a -> String }
// Sortable :: { ...Column a, sort :: a -> Number }

// widest :: Sortable { goals :: Number } -> String
const widest = column => column.${pick} ({ goals: 3 });
`;
    expect(messages(source('value'))).toEqual([]);
    expect(messages(source('sort'))).not.toEqual([]);
  });

  test('Partial makes every field optional and keeps their types', () => {
    const source = (overrides: string) => `
// Messages :: { close :: String, count :: Number -> String }

// translate :: Partial Messages -> String | Undefined
const translate = messages => messages.close;

translate (${overrides});
`;
    expect(messages(source('{ close: "Sluiten" }'))).toEqual([]);
    expect(messages(source('{}'))).toEqual([]);
    expect(messages(source('{ close: 3 }'))).toHaveLength(1);
  });
});
