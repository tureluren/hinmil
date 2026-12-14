// A string literal that is not one of a union's string literals is almost
// always a typo.  The message names only the allowed strings, with the
// closest one, instead of the whole union:
//
//   Type mismatch: 'paidd' is not one of 'draft', 'paid', 'sent' (did you mean 'paid'?)
//
// The union may hold other members too (a query-builder selector also
// takes relations and filters); those are left out of the message.

import { InferenceEngine } from '../../src/infer';
import { resetTypeVarCounter } from '../../src/hm/types';
import { classifyDiagnosticCode, HM_TYPE_MISMATCH } from '../../src/services/diagnosticCodes';

beforeEach(() => resetTypeVarCounter());

function errors(src: string): string[] {
  return new InferenceEngine().infer(src).diagnostics
    .filter(d => d.severity !== 3)
    .map(d => d.message);
}

const INVOICES = `
// Status :: 'draft' | 'sent' | 'paid'

// markInvoice :: Status -> String
const markInvoice = status => "Invoice is " + status;

// Column :: 'id' | 'customer' | 'total' | 'dueDate' | { sortBy :: String }

// exportColumns :: [Column] -> Number
const exportColumns = columns => columns.length;

// Toast :: { message :: String, intent :: 'success' | 'warning' | 'danger' }

// showToast :: Toast -> String
const showToast = toast => toast.message;
`;

describe('a string literal outside a union of literals', () => {
  test('listed literals are accepted', () => {
    expect(errors(INVOICES + `
const paid = markInvoice ("paid");
const exported = exportColumns (["customer", "total", { sortBy: "dueDate" }]);
const saved = showToast ({ message: "Invoice saved", intent: "success" });
`)).toEqual([]);
  });

  test('an argument: the allowed strings and the closest one', () => {
    expect(errors(INVOICES + `
const paid = markInvoice ("paidd");
`)).toEqual([`Type mismatch: 'paidd' is not one of 'draft', 'paid', 'sent' (did you mean 'paid'?)`]);
  });

  test('a list element: other members of the union are left out', () => {
    expect(errors(INVOICES + `
const exported = exportColumns (["customer", "dueDat"]);
`)).toEqual([`Type mismatch: 'dueDat' is not one of 'customer', 'dueDate', 'id', 'total' (did you mean 'dueDate'?)`]);
  });

  test('a record field, also a const bound to a literal', () => {
    expect(errors(INVOICES + `
const failed = showToast ({ message: "Payment failed", intent: "dangr" });
const level = "warnign";
const late = showToast ({ message: "Invoice overdue", intent: level });
`)).toEqual([
      `Type mismatch: 'dangr' is not one of 'danger', 'success', 'warning' (did you mean 'danger'?)`,
      `Type mismatch in field 'intent': 'warnign' is not one of 'danger', 'success', 'warning' (did you mean 'warning'?)`,
    ]);
  });

  test('a JSX attribute', () => {
    expect(errors(`
// Badge :: { label :: String, tone :: 'info' | 'warning' | 'danger' } -> ReactElement
const Badge = ({ label, tone }) => <span className={"badge " + tone}>{label}</span>;

const typo = <Badge label="Overdue" tone="dangr" />;
`)).toEqual([`Type mismatch: 'dangr' is not one of 'danger', 'info', 'warning' (did you mean 'danger'?)`]);
  });

  test('no suggestion when nothing is close', () => {
    expect(errors(INVOICES + `
const archived = markInvoice ("archived");
`)).toEqual([`Type mismatch: 'archived' is not one of 'draft', 'paid', 'sent'`]);
  });

  test('a long list is cut off', () => {
    const months = ['january', 'february', 'march', 'april', 'may', 'june', 'july',
      'august', 'september', 'october', 'november', 'december', 'quarter', 'year'];
    const [message] = errors(`
// Period :: ${months.map(m => `'${m}'`).join(' | ')}

// revenueFor :: Period -> Number
const revenueFor = period => period === "year" ? 12000 : 1000;

const total = revenueFor ("agust");
`);
    expect(message).toMatch(/^Type mismatch: 'agust' is not one of ('[a-z]+', ){11}'[a-z]+' and 2 more \(did you mean 'august'\?\)$/);
  });

  test('a plain String keeps the type message', () => {
    expect(errors(INVOICES + `
// labelFor :: String -> String
const labelFor = text => markInvoice (text);
`)).toEqual([expect.stringMatching(/^Type mismatch: Cannot unify /)]);
  });

  test('classified as a type mismatch, whatever the literals say', () => {
    expect(classifyDiagnosticCode(`Type mismatch: 'Unknown field' is not one of 'Missing required field'`)).toBe(HM_TYPE_MISMATCH);
  });
});
