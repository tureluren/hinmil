// Hover documentation end to end: the real language server on a small shop
// whose modules explain themselves in JSDoc blocks, plain block comments and
// line comments, next to their signatures.
import { startLanguageServer, LspClient } from '../helpers/lspHarness';

const PRICES = `// Prices of the shop.
import { round } from "./round";

/**
 * Prices are stored without VAT, because the rate differs per country.
 *
 * withVat :: Number -> Number -> Number
 *
 * @param rate  a fraction, so 0.21 and not 21
 * @see {@link discounted}
 * @example
 * withVat (0.21) (100)
 */
export const withVat = rate => price => round (price * (1 + rate));

// Never below zero: a voucher can be worth more than the order.
// discounted :: Number
//   -> Number
//   -> Number
// The order of the arguments allows partial application.
export const discounted = voucher => price => Math.max (0, price - voucher);

// eslint-disable-next-line no-unused-vars
// shipping :: Number -> Number
export const shipping = total => total > 50 ? 0 : 5; // free above 50
export const handling = 2;

// Not about the next line.

export const gift = 3;
`;

const CART = `import { withVat, discounted } from "./prices";
import * as prices from "./prices";

// Belgian rate, "standard" since 1996.
// total :: Number -> Number
const total = amount => {
  /* Vouchers come first. */
  const net = discounted (5) (amount);
  return withVat (0.21) (net);
};

total (prices.discounted (1) (2));
`;

const files = {
  'hinmil.config.json': '{}',
  'src/round.js': '// round :: Number -> Number\nexport const round = n => Math.round (n);\n',
  'src/prices.js': PRICES,
  'src/cart.js': CART,
  'quiet/hinmil.config.json': JSON.stringify({ settings: { hover: { documentation: 'off' }, diagnostics: { enabled: false } } }),
  'quiet/cart.js': '// Sum of the lines.\n// sum :: Number -> Number\nconst sum = n => n;\n',
  'loud/hinmil.config.json': JSON.stringify({ settings: { hover: { documentation: 'always' }, diagnostics: { enabled: false } } }),
  'loud/cart.js': '/** Sum of the lines. */\nconst sum = n => n + 1;\n',
};

jest.setTimeout(30000);
let client: LspClient;

beforeAll(async () => {
  client = await startLanguageServer({ files, workspaceFolders: ['.', 'quiet', 'loud'] });
}, 60000);
afterAll(async () => { await client.stop(); });

const hover = async (file: keyof typeof files, needle: string, delta = 0): Promise<string> => {
  const uri = client.open(file);
  const before = files[file].slice(0, files[file].indexOf(needle) + delta).split('\n');
  const result = await client.request<{ contents: { value: string } } | null>('textDocument/hover', {
    textDocument: { uri },
    position: { line: before.length - 1, character: before[before.length - 1].length },
  });
  return result?.contents.value ?? '';
};

const docs = (value: string): string | undefined => value.split('\n---\n\n').slice(1).pop();

describe('hover documentation', () => {
  test('a JSDoc block: prose and tags, without the signature', async () => {
    const value = await hover('src/prices.js', 'withVat = ');
    expect(value).toContain('Number -> Number -> Number');
    expect(docs(value)).toBe([
      'Prices are stored without VAT, because the rate differs per country.',
      '',
      '*@param* `rate` — a fraction, so 0.21 and not 21',
      '',
      '*@see* `discounted`',
      '',
      '*@example*',
      '```js',
      'withVat (0.21) (100)',
      '```',
    ].join('\n'));
  });

  test('imported names show the comment of the file that declares them', async () => {
    expect(docs(await hover('src/cart.js', 'withVat (0.21)'))).toMatch(/^Prices are stored without VAT/);
    const voucher = 'Never below zero: a voucher can be worth more than the order.\n'
      + 'The order of the arguments allows partial application.';
    expect(docs(await hover('src/cart.js', 'discounted (5)'))).toBe(voucher);
    expect(docs(await hover('src/cart.js', 'prices.discounted', 8))).toBe(voucher);
  });

  test('local names, but not parameters', async () => {
    expect(docs(await hover('src/cart.js', 'total (prices'))).toBe('Belgian rate, "standard" since 1996.');
    expect(docs(await hover('src/cart.js', 'net)'))).toBe('Vouchers come first.');
    const parameter = await hover('src/cart.js', 'amount =>');
    expect(parameter).toContain('Number');
    expect(docs(parameter)).toBeUndefined();
  });

  test('tool comments, trailing comments and detached comments are not documentation', async () => {
    for (const name of ['shipping = ', 'handling = ', 'gift = ']) {
      const value = await hover('src/prices.js', name);
      expect(value).toContain('Number');
      expect(docs(value)).toBeUndefined();
    }
  });

  test('"off" shows types only, and hover works without diagnostics', async () => {
    const value = await hover('quiet/cart.js', 'sum = ');
    expect(value).toContain('Number -> Number');
    expect(docs(value)).toBeUndefined();
  });

  test('JSDoc blocks are left to the TypeScript extension while it is active', async () => {
    client.connection.sendNotification('hinmil/typescriptLanguageFeatures', { active: true });
    try {
      expect(docs(await hover('src/cart.js', 'withVat (0.21)'))).toBeUndefined();
      expect(docs(await hover('src/cart.js', 'total (prices'))).toContain('Belgian rate');
      expect(docs(await hover('loud/cart.js', 'sum = '))).toBe('Sum of the lines.');
    } finally {
      client.connection.sendNotification('hinmil/typescriptLanguageFeatures', { active: false });
    }
  });
});
