// ============================================================================
// Documentation — the prose in the comment above a declaration, for hover
//
// Plain language: people explain WHY next to the signature.  This file finds
// the comment directly above the declaration of the hovered name (in this
// file, or in the file it is imported from), leaves out the type notes the
// hover already shows, and turns the rest into markdown.
//
// Purely syntactic, like ./definitions, which finds the declaration.
// ============================================================================

import { fileURLToPath } from 'url';
import type { Hover } from 'vscode-languageserver/node';
import { extractProseAbove } from '../commentParser';
import { CodeDefinitionOptions, findCodeDefinition, parseCached } from './definitions';

export interface DocumentationOptions extends Pick<CodeDefinitionOptions, 'readSource'> {
  /** Leave out JSDoc blocks, because another extension already shows them. */
  skipJSDoc: boolean;
}

/** The nodes from the root down to the outermost node spanning exactly
 *  `start`–`end`, or null when there is none. */
function pathTo(node: any, start: number, end: number): any[] | null {
  if (!node || typeof node.type !== 'string' || node.start > start || node.end < end) return null;
  if (node.start === start && node.end === end && node.type !== 'Program') return [node];
  for (const key of Object.keys(node)) {
    const child = node[key];
    for (const c of Array.isArray(child) ? child : [child]) {
      const rest = c && typeof c === 'object' ? pathTo(c, start, end) : null;
      if (rest) return [node, ...rest];
    }
  }
  return null;
}

/**
 * Where the comment of a declared name belongs: the start of the statement (or
 * object property) that declares it.  Null for names without a comment of
 * their own, such as parameters: the comment above is about the function.
 */
function commentAnchor(ast: any, start: number, end: number): number | null {
  const nodes = pathTo(ast, start, end);
  if (!nodes) return null;
  for (let i = nodes.length - 1; i >= 0; i--) {
    const node = nodes[i];
    const parent = nodes[i - 1];
    switch (parent?.type) {
      case 'Program':
      case 'BlockStatement':
      case 'StaticBlock':
      case 'SwitchCase':
        return node.start;
      case 'ObjectExpression':
        return node.start;
      case 'VariableDeclaration':
        // `const a = 1, b = 2`: a comment above the statement is about `a`.
        if (parent.declarations[0] !== node) return node.start;
        break;
      case 'VariableDeclarator':
      case 'FunctionDeclaration':
      case 'ClassDeclaration':
        if (parent.id !== node) return null;
        break;
      case 'Property':
      case 'ObjectProperty':
      case 'ObjectPattern':
      case 'ArrayPattern':
      case 'RestElement':
      case 'AssignmentPattern':
      case 'ExportNamedDeclaration':
      case 'ExportDefaultDeclaration':
      case 'ExpressionStatement':
      case 'AssignmentExpression':
      case 'MemberExpression':
        break;
      default:
        return null;
    }
  }
  return null;
}

/** `{@link Order}` / `{@link Order|the order}` → the text a reader needs. */
function inlineTags(line: string): string {
  return line.replace(/\{@(?:link|linkcode|linkplain)\s+([^}\s|]+)(?:[\s|]+([^}]*))?\}/g,
    (_, target: string, text?: string) => text?.trim() || `\`${target}\``);
}

/** JSDoc tags as markdown: `@param rate  a fraction` → *@param* `rate` — a fraction. */
export function formatDocumentation(prose: string): string {
  const out: string[] = [];
  let inFence = false;
  let inExample = false;
  const closeExample = (): void => {
    if (!inExample) return;
    while (out[out.length - 1] === '') out.pop();
    out.push('```');
    inExample = false;
  };
  const lines = prose.split('\n');
  lines.forEach((line, i) => {
    const tag = inFence ? null : /^\s*@(\w+)\s*(.*)$/.exec(line);
    if (!tag) {
      if (!inExample && /^\s*```/.test(line)) inFence = !inFence;
      out.push(inFence || inExample ? line : inlineTags(line));
      return;
    }
    closeExample();
    const [, name, rest] = tag;
    if (out.length > 0 && out[out.length - 1] !== '') out.push('');
    if (name === 'example') {
      out.push(rest ? `*@example* ${inlineTags(rest)}` : '*@example*');
      const next = lines.slice(i + 1).find(l => l.trim() !== '');
      if (next !== undefined && !/^\s*(?:```|@\w)/.test(next)) {
        out.push('```js');
        inExample = true;
      }
      return;
    }
    const named = /^(?:param|arg|argument|prop|property)$/.test(name)
      ? /^(\{[^}]*\}\s*)?(\[[^\]]*\]|[\w$.]+)\s*(?:-\s+)?(.*)$/.exec(rest)
      : null;
    if (named) {
      const type = named[1] ? ` \`${named[1].trim()}\`` : '';
      out.push(`*@${name}*${type} \`${named[2]}\`${named[3] ? ` — ${inlineTags(named[3])}` : ''}`);
    } else {
      out.push(`*@${name}*${rest ? ` ${inlineTags(rest)}` : ''}`);
    }
  });
  closeExample();
  if (inFence) out.push('```');
  return out.join('\n').trim();
}

/** The documentation (markdown) of the name at `offset`, or null. */
export function findDocumentation(
  source: string,
  uri: string,
  offset: number,
  options: DocumentationOptions,
): string | null {
  const target = findCodeDefinition(source, uri, offset, { includeLocal: true, readSource: options.readSource })?.targets[0];
  if (!target || target.end === 0) return null; // unknown, or a whole module
  const text = target.path === fileURLToPath(uri) ? source : options.readSource?.(target.path);
  if (text == null) return null;
  const ast = parseCached(target.path, text);
  const anchor = ast ? commentAnchor(ast, target.start, target.end) : null;
  if (anchor === null) return null;
  const prose = extractProseAbove(text, anchor, options.skipJSDoc);
  return prose ? formatDocumentation(prose) || null : null;
}

/** Put the documentation below the types of a hover. */
export function withDocumentation(hover: Hover, documentation: string | null): Hover {
  const contents = hover.contents;
  if (!documentation || typeof contents !== 'object' || !('kind' in contents)) return hover;
  return { ...hover, contents: { ...contents, value: `${contents.value}\n\n---\n\n${documentation}` } };
}
