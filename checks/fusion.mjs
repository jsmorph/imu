import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {loadFusion} from "../host/fusion.mjs";
import {bits, fromBits, vector, words} from "./words.mjs";

const fusion = await loadFusion(readFileSync("dist/fusion.wasm"));
assert.equal(fusion.ready([], []), false);
for (const line of readFileSync(0, "utf8").trimEnd().split("\n")) {
  const [op, ...args] = line.split("|");
  const [t, l] = args.splice(-2);
  const inputs = args.map(vector);
  const out = fusion[op](...inputs, fromBits(t), fromBits(l));
  assert.deepEqual(inputs, args.map(vector));
  if (!out.stage) assert.equal(fusion.ready(out.state, out.prior), true);
  console.log([out.stage, out.code, bits(out.lo), bits(out.hi)].join("\n"));
  console.log(words(out.state));
  console.log(words(out.prior));
}
