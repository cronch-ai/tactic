// A node for scripts/test.py: the protocol's reference node (`cronch-protocol/node`, from the
// release `protocol-release` pins), holding what translating a library made.
//
//   node tests/node.mjs <objects dir> <summary.json>
//
// It serves every object in <objects dir> to `fetch`, and answers `solve` of a theorem's goal in
// the translator's summary with the theorem's construction, as a node answers from its store by
// identity. Its descriptor lists the languages in <objects dir>, as a node that answers goals in
// them does. It prints its URL, then serves until stdin closes, then prints the objects a `solve`
// carried to it, as a JSON list of their CIDs.
import fs from "node:fs";
import http from "node:http";
import path from "node:path";
import * as cronch from "cronch-protocol";
import { answer, implementedBy, maxMessage, newKey, wellKnown } from "cronch-protocol/node";

const [dir, summaryFile] = process.argv.slice(2);
const objects = new Map();
for (const name of fs.readdirSync(dir)) {
  objects.set(name, cronch.decodeObject(fs.readFileSync(path.join(dir, name))));
}
const stored = new Set(objects.keys());
const constructions = new Map();
for (const ref of Object.values(JSON.parse(fs.readFileSync(summaryFile, "utf8")).refs)) {
  if (ref[0] === "value") constructions.set(ref[2], objects.get(ref[1]));
}
const node = {
  key: newKey(),
  objects,
  solve: (goal) => constructions.get(cronch.contentHash({ ...goal, type: "goal" })),
};
const languages = [...objects].filter(([, o]) => o.type === "language").map(([h]) => h);

// The reference node's `serve`, with a descriptor that lists `languages`.
let described;
const server = http.createServer(async (request, response) => {
  if (request.method === "GET" && request.url === wellKnown) {
    return response.writeHead(200, { "content-type": "application/cbor" }).end(described);
  }
  const parts = [];
  for await (const part of request) parts.push(part);
  const answered = await answer(node, new Uint8Array(Buffer.concat(parts)));
  if (answered.status !== 200) return response.writeHead(answered.status).end();
  response.writeHead(200, { "content-type": "application/cbor" }).end(answered.body);
});
server.listen(0, "127.0.0.1", () => {
  const url = `http://127.0.0.1:${server.address().port}/`;
  described = cronch.encodeDescriptor({
    endpoint: url,
    versions: [1n],
    extensions: implementedBy(node),
    languages,
    keys: [node.key.public],
    max_message_bytes: BigInt(maxMessage),
  });
  console.log(url);
});
process.stdin.resume();
process.stdin.on("end", () => {
  server.close();
  console.log(JSON.stringify([...objects.keys()].filter((h) => !stored.has(h)).sort()));
  process.exit(0);
});
