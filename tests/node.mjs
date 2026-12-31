// A node for scripts/test.py: the protocol's reference node (`cronch-protocol/node`, from the
// release `protocol-release` pins), holding what translating a library made.
//
//   node tests/node.mjs <objects dir> <summary.json> [--languages-only | --signed-only | --accounts | --small]
//
// It serves every object in <objects dir> to `fetch`, and answers `solve` of a theorem's goal in
// the translator's summary with the theorem's construction, as a node answers from its store by
// identity. Its descriptor lists the languages in <objects dir>, as a node that answers goals in
// them does. With --languages-only it holds the languages and nothing else: a node that lists
// lean4 but hasn't read Lean's own definitions, so it answers `missing` for a goal that links
// them. With --signed-only it holds nothing it can send, and answers every `solve` that it wants
// it signed (signed-v1.md, Section 7), as the platform's node does on a miss. With --accounts it
// answers only calls signed by a key registered with it, as `cronch login` does: `POST /keys` with
// the API key `test-api-key`, any other being refused with 401. With --small its descriptor lists no language and takes
// messages of 16 KB at most, so a goal that carries its definitions is too large. It prints its URL, then serves until stdin closes, then prints the objects a `solve`
// carried to it, as a JSON list of their CIDs, and the numbers of `solve`s it answered and of
// `fetch`es, on one line: {"carried": [...], "solves": n, "fetches": n}.
import fs from "node:fs";
import http from "node:http";
import path from "node:path";
import * as cronch from "cronch-protocol";
import { answer, implementedBy, maxMessage, newKey, signatureRequired, wellKnown } from "cronch-protocol/node";

const [dir, summaryFile, only] = process.argv.slice(2);
const objects = new Map();
for (const name of fs.readdirSync(dir)) {
  const object = cronch.decodeObject(fs.readFileSync(path.join(dir, name)));
  if (only !== "--languages-only" || object.type === "language") objects.set(name, object);
}
const stored = new Set(objects.keys());
const constructions = new Map();
for (const ref of Object.values(JSON.parse(fs.readFileSync(summaryFile, "utf8")).refs)) {
  if (ref[0] === "value" && objects.has(ref[1])) constructions.set(ref[2], objects.get(ref[1]));
}
let solves = 0;
let fetches = 0;
const most = only === "--small" ? 16 * 1024 : maxMessage;
const accounts = new Set();
const languages = [...objects].filter(([, o]) => o.type === "language").map(([h]) => h);
const node = {
  key: newKey(),
  objects,
  languages,
  solve: (goal, signer) => {
    solves += 1;
    if (only === "--signed-only") return signatureRequired;
    if (only === "--accounts" && !accounts.has(signer)) return signatureRequired;
    return constructions.get(cronch.contentHash({ ...goal, type: "goal" }));
  },
};

// The reference node's `serve`, with a descriptor that lists `languages`.
let described;
const server = http.createServer(async (request, response) => {
  if (request.method === "GET" && request.url === wellKnown) {
    return response.writeHead(200, { "content-type": "application/cbor" }).end(described);
  }
  const parts = [];
  for await (const part of request) parts.push(part);
  const bytes = new Uint8Array(Buffer.concat(parts));
  if (only === "--accounts" && request.method === "POST" && request.url === "/keys") {
    if (request.headers.authorization !== "Bearer test-api-key") return response.writeHead(401).end();
    accounts.add(JSON.parse(Buffer.from(bytes).toString()).key);
    return response.writeHead(201).end();
  }
  if (bytes.length > most) return response.writeHead(413).end();
  if (cronch.decodeEnvelope(bytes).payload.type === "fetch") fetches += 1;
  const answered = await answer(node, bytes);
  if (answered.status !== 200) return response.writeHead(answered.status).end();
  response.writeHead(200, { "content-type": "application/cbor" }).end(answered.body);
});
server.listen(0, "127.0.0.1", () => {
  const url = `http://127.0.0.1:${server.address().port}/`;
  described = cronch.encodeDescriptor({
    endpoint: url,
    versions: [1n],
    extensions: implementedBy(node),
    languages: only === "--small" ? [] : languages,
    keys: [node.key.public],
    max_message_bytes: BigInt(most),
  });
  console.log(url);
});
process.stdin.resume();
process.stdin.on("end", () => {
  server.close();
  const carried = [...objects.keys()].filter((h) => !stored.has(h)).sort();
  console.log(JSON.stringify({ carried, solves, fetches }));
  process.exit(0);
});
