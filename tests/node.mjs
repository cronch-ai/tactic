// A node for scripts/test.py: the protocol's reference node (`cronch-protocol/node`, from the
// release `protocol-release` pins), holding what translating a library made.
//
//   node tests/node.mjs <objects dir> <summary.json> [<task goal>]
//
// It serves every object in <objects dir> to `fetch`, and answers `solve` of a theorem's goal in
// the translator's summary with the theorem's construction, as a node answers from its store by
// identity; `<task goal>` it answers only to a signed `solve`, as a node that works on a goal only
// as someone's task. It hosts a bounty log (`exchange/v1`), and runs jobs (`jobs/v1`). It prints
// its URL, then serves until stdin closes, then prints `log <entries> jobs <solves signed>`.
import fs from "node:fs";
import path from "node:path";
import * as cronch from "cronch-protocol";
import { hostLog, newKey, serve } from "cronch-protocol/node";

const [dir, summaryFile, taskGoal] = process.argv.slice(2);
const objects = new Map();
for (const name of fs.readdirSync(dir)) {
  objects.set(name, cronch.decodeObject(fs.readFileSync(path.join(dir, name))));
}
const constructions = new Map();
for (const ref of Object.values(JSON.parse(fs.readFileSync(summaryFile, "utf8")).refs)) {
  if (ref[0] === "value") constructions.set(ref[2], objects.get(ref[1]));
}
let signedSolves = 0;
const node = {
  key: newKey(),
  objects,
  solve: (goal, signer) => {
    if (signer) signedSolves++;
    const hash = cronch.contentHash({ ...goal, type: "goal" });
    if (hash === taskGoal && !signer) return undefined;
    return constructions.get(hash);
  },
};
hostLog(node);
const served = await serve(node);
console.log(served.url);
process.stdin.resume();
process.stdin.on("end", () => {
  console.log(`log ${node.log.entries.length} jobs ${signedSolves}`);
  served.close();
  process.exit(0);
});
