// `url` for the browser build: only file URLs, the way the server uses them.

export function fileURLToPath(u: string | URL): string {
  const parsed = typeof u === 'string' ? new URL(u) : u;
  if (parsed.protocol !== 'file:') throw new TypeError('The URL must be of scheme file');
  return decodeURIComponent(parsed.pathname);
}

export function pathToFileURL(p: string): URL {
  return new URL('file://' + p.split('/').map(encodeURIComponent).join('/'));
}

const URLClass = URL;
export { URLClass as URL };
export default { fileURLToPath, pathToFileURL, URL: URLClass };
