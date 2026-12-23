// A node for scripts/test.py: the protocol's reference node (`cronch-protocol/node`, from the
// release `protocol-release` pins), holding what translating a library made.
//
//   node tests/node.mjs <objects dir> <summary.json>
//
// It serves every object in <objects dir> to `fetch`, and answers `solve` of a theorem's goal in
// the translator's summary with the theorem's construction, as a node answers from its store by
// identity. It prints its URL, then serves until stdin closes.
import fs from "node:fs";
import path from "node:path";
import * as cronch from "cronch-protocol";
import { newKey, serve } from "cronch-protocol/node";

const [dir, summaryFile] = process.argv.slice(2);
const objects = new Map();
for (const name of fs.readdirSync(dir)) {
  objects.set(name, cronch.decodeObject(fs.readFileSync(path.join(dir, name))));
}
const constructions = new Map();
for (const ref of Object.values(JSON.parse(fs.readFileSync(summaryFile, "utf8")).refs)) {
  if (ref[0] === "value") constructions.set(ref[2], objects.get(ref[1]));
}
const node = {
  key: newKey(),
  objects,
  solve: (goal) => constructions.get(cronch.contentHash({ ...goal, type: "goal" })),
};
const served = await serve(node);
console.log(served.url);
process.stdin.resume();
process.stdin.on("end", () => {
  served.close();
  process.exit(0);
});
