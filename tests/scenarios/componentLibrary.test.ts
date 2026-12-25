// ============================================================================
// A component library in plain JavaScript: state without a first value,
// optional props with defaults, callbacks that ignore what they get, lists of
// columns, and a build script with Node's own modules.  Every pattern that is
// accepted has a real mistake next to it that is still reported.
// ============================================================================

import { TempProject } from '../helpers/project';

describe('a component library', () => {
  const project = new TempProject('component-library');
  beforeAll(() => project.setup());
  afterAll(() => project.cleanup());

  const messages = (source: string): string[] =>
    project.inferSource('part.jsx', source).diagnostics.filter(d => d.severity !== 3).map(d => d.message);

  test('state that starts empty takes a value of its own type later', () => {
    const source = (use: string): string => `
      import { useState } from 'react';
      // Bars :: { values :: [Number] } -> ReactElement
      export const Bars = ({ values }) => {
        const [active, setActive] = useState(null);
        return <div onBlur={() => setActive(null)} onClick={() => setActive(3)}>{active === null ? null : ${use}}</div>;
      };`;
    expect(messages(source('values[active]'))).toEqual([]);
    expect(messages(source('active.toUpperCase()'))).toEqual([expect.stringContaining("'toUpperCase'")]);
  });

  test('a function as the first state is called once', () => {
    const source = (use: string): string => `
      import { useState } from 'react';
      export const useRoute = () => {
        const [route] = useState(() => "start");
        return ${use};
      };`;
    expect(messages(source('route.toUpperCase()'))).toEqual([]);
    expect(messages(source('route.toFixed(1)'))).toEqual([expect.stringContaining("'toFixed'")]);
  });

  test('an unannotated first state is no Null and no function', () => {
    expect(messages(`
      import { useState } from 'react';
      const useDraft = initial => {
        const [draft, setDraft] = useState(initial);
        setDraft(initial);
        return draft;
      };
      export const size = useDraft(3);
      export const name = useDraft("x");
      // useMedia :: Any -> Boolean
      export const useMedia = media => {
        const [matches, setMatches] = useState(media.matches);
        setMatches(media.matches);
        return matches;
      };`)).toEqual([]);
  });

  const TABLE = `
      // Column :: { key :: String, render :: a -> String, sortValue :: (a -> Number) | Undefined }
      // tableOf :: ([Column a], [a]) -> String
      const tableOf = (columns, rows) => rows.map(r => columns.map(c => c.render(r)).join(" ")).join("\\n");
      const rows = [{ n: 1 }];`;

  test('a column may ignore its row', () => {
    expect(messages(`${TABLE}
      export const one = tableOf([{ key: "a", render: () => "x" }, { key: "b", render: r => String(r.n) }], rows);
      const columns = [{ key: "a", render: () => "x", sortValue: r => r.n }];
      export const two = tableOf(columns, rows);`)).toEqual([]);
    expect(messages(`${TABLE}
      export const bad = tableOf([{ key: "a", render: () => 5 }], rows);`).length).toBeGreaterThan(0);
  });

  test('a list of texts is checked text by text against its choices', () => {
    const source = (last: string): string => `
      // Form :: { results :: ["win" | "draw" | "loss"] } -> ReactElement
      const Form = ({ results }) => <b>{results.length}</b>;
      export const Last = () => <Form results={["win", "${last}"]} />;`;
    expect(messages(source('loss'))).toEqual([]);
    expect(messages(source('lost'))).toEqual([expect.stringContaining('lost')]);
  });

  test('a default removes Undefined, a quoted key can be destructured, a comparison proves presence', () => {
    expect(messages(`
      // Mark :: { size :: Number | Undefined, "aria-label" :: String } -> String
      export const Mark = ({ size = 20, "aria-label": label }) => label.trim() + size.toFixed(1);
      // Sort :: { key :: String, descending :: Boolean }
      // arrow :: (Sort | Null, String) -> String
      export const arrow = (sort, key) => (sort?.key === key ? (sort.descending ? "down" : "up") : "");`)).toEqual([]);
    expect(messages(`
      // Mark :: { size :: Number | Undefined } -> String
      export const Mark = ({ size }) => size.toFixed(1);`).length).toBeGreaterThan(0);
  });

  test('the key of an entry says nothing about its value', () => {
    expect(messages(`
      // storiesOf :: Any -> [Any]
      export const storiesOf = module => Object.entries(module)
        .filter(([name]) => name !== "default")
        .map(([name, story]) => story.render(name));`)).toEqual([]);
  });

  test('a build script: a replacement by function, a URL and options', () => {
    expect(messages(`
      import { readdirSync } from 'node:fs';
      import { fileURLToPath } from 'node:url';
      const root = fileURLToPath(new URL("./src", import.meta.url));
      export const files = readdirSync(root, { recursive: true }).map(f => f.replace(/^./, c => c.toUpperCase()));
      export const words = "a-b".replaceAll(/-(\\w)/g, (_, letter) => letter);`)).toEqual([]);
    expect(messages(`export const bad = "a".replace("a", 5);`).length).toBeGreaterThan(0);
  });

  test('a callback in a list of records knows its own row', () => {
    const source = (first: string, second: string): string => `
      // Column :: { key :: String, render :: a -> String, sortValue :: (a -> Number) | Undefined }
      // Row :: { name :: String, points :: Number }

      // columns :: [Column Row]
      export const columns = [
        { key: "name", render: row => ${first} },
        { key: "points", render: row => String(row.points), sortValue: row => ${second} }
      ];`;
    expect(messages(source('row.name', 'row.points'))).toEqual([]);
    expect(messages(source('row.nme', 'row.points'))).toEqual([expect.stringContaining("'nme'")]);
    expect(messages(source('row.name', 'row.point'))).toEqual([expect.stringContaining("'point'")]);
  });

  test('so does a function in a list, and a list inside a record or a prop', () => {
    const source = (inList: string, inRecord: string, inProp: string): string => `
      // Row :: { name :: String }
      // Column :: { key :: String, render :: a -> String }
      // TableProps :: { columns :: [Column a], rows :: [a], marks :: [a -> Boolean] | Undefined }

      // texts :: [Row -> String]
      export const texts = [row => row.name, row => ${inList}];
      // table :: { title :: String, columns :: [Column Row] | Undefined }
      export const table = { title: "Teams", columns: [{ key: "name", render: row => ${inRecord} }] };
      // Table :: TableProps -> ReactElement
      const Table = ({ columns, rows }) => <p>{rows.map(row => columns.map(c => c.render(row)))}</p>;
      // Head :: { columns :: [Column Row] } -> ReactElement
      const Head = ({ columns }) => <p>{columns.length}</p>;
      // Page :: { rows :: [Row] } -> ReactElement
      export const Page = ({ rows }) => (
        <>
          <Head columns={[{ key: "name", render: row => ${inProp} }]} />
          <Table columns={[{ key: "name", render: row => row.name }]} marks={[row => row.name === "x", () => true]} rows={rows} />
        </>
      );`;
    expect(messages(source('row.name', 'row.name', 'row.name'))).toEqual([]);
    expect(messages(source('row.nme', 'row.name', 'row.name'))).toEqual([expect.stringContaining("'nme'")]);
    expect(messages(source('row.name', 'row.nme', 'row.name'))).toEqual([expect.stringContaining("'nme'")]);
    expect(messages(source('row.name', 'row.name', 'row.nme'))).toEqual([expect.stringContaining("'nme'")]);
  });

  test('a list whose row type is not known yet does not settle it by its first callback', () => {
    expect(messages(`
      // Row :: { name :: String, marks :: [String] }
      // Content :: ReactElement | String | Number | Undefined | [Content]
      // Column :: { key :: String, render :: (a -> Content) | Undefined }
      // nameOf :: Row -> String
      const nameOf = row => row.name;
      // Table :: { columns :: [Column a], rows :: [a] } -> ReactElement
      const Table = ({ columns, rows }) => <p>{columns.length + rows.length}</p>;
      // Page :: { rows :: [Row] } -> ReactElement
      export const Page = ({ rows }) => (
        <Table
          columns={[
            { key: "name", render: row => (row.marks.length === 0 ? row.name : <b>{row.name + "!"}</b>) },
            { key: "text", render: row => nameOf(row) }
          ]}
          rows={rows}
        />
      );`)).toEqual([]);
  });
});
