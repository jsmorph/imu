import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {loadVelocity} from "../host/velocity.mjs";

const velocity = await loadVelocity(readFileSync(process.argv[2]));
const empty = Array.from({length: 8}, () => []);
assert.throws(() => velocity(new Array(8), 1), TypeError);
assert.throws(() => velocity([new Array(3), ...empty.slice(1)], 1), TypeError);
assert.throws(() => velocity([Array(259).fill(0), ...empty.slice(1)], 1), RangeError);
assert.throws(() => velocity(empty, "1"), TypeError);

const word = new DataView(new ArrayBuffer(8));

function fromBits(s) {
  word.setBigUint64(0, BigInt(s), true);
  return word.getFloat64(0, true);
}

function bits(x) {
  word.setFloat64(0, x, true);
  return word.getBigUint64(0, true).toString();
}

for (const line of readFileSync(0, "utf8").trimEnd().split("\n")) {
  const fields = line.split("|");
  const threshold = fromBits(fields.pop());
  const inputs = fields.map(s => s ? s.split(",").map(fromBits) : []);
  const {status, verdict, lo, hi, lower, upper} = velocity(inputs, threshold);
  console.log([status, verdict, bits(lo), bits(hi)].join("\n"));
  for (const a of [lower, upper]) console.log("[" + a.map(bits).join(",") + "]");
}
