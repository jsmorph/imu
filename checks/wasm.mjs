import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {loadVelocity} from "../host/velocity.mjs";
import {bits, fromBits, vector, words} from "./words.mjs";

const velocity = await loadVelocity(readFileSync(process.argv[2]));
const empty = Array.from({length: 8}, () => []);
assert.throws(() => velocity(new Array(8), 1), TypeError);
assert.throws(() => velocity([new Array(3), ...empty.slice(1)], 1), TypeError);
assert.throws(() => velocity([Array(259).fill(0), ...empty.slice(1)], 1), RangeError);
assert.throws(() => velocity(empty, "1"), TypeError);

for (const line of readFileSync(0, "utf8").trimEnd().split("\n")) {
  const fields = line.split("|");
  const threshold = fromBits(fields.pop());
  const inputs = fields.map(vector);
  const {status, verdict, lo, hi, lower, upper} = velocity(inputs, threshold);
  console.log([status, verdict, bits(lo), bits(hi)].join("\n"));
  for (const a of [lower, upper]) console.log(words(a));
}
