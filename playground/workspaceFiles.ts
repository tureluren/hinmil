// The files a page may add to the playground's workspace (an example loaded
// with #load=…): relative paths without `..`, mounted under /playground.
// Anything else is dropped, so a loaded file can never replace the bundled
// stubs under /hinmil.

export function workspaceFiles(extra: unknown): Record<string, string> {
  const out: Record<string, string> = {};
  if (!extra || typeof extra !== 'object') return out;
  for (const [p, text] of Object.entries(extra as Record<string, unknown>)) {
    if (typeof text !== 'string') continue;
    const parts = p.split('/').filter(part => part !== '' && part !== '.');
    if (p.startsWith('/') || parts.length === 0 || parts.includes('..')) continue;
    out[`/playground/${parts.join('/')}`] = text;
  }
  return out;
}
