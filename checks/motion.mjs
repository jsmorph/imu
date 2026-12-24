import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {loadMotion} from "../host/motion.mjs";
import {fromBits, vector, words} from "./words.mjs";

const {rotation, predict, inject} = await loadMotion(readFileSync("dist/motion.wasm"));
assert.throws(() => rotation(Array(17).fill(0)), RangeError);
assert.throws(() => inject([], new Array(18)), TypeError);
assert.throws(() => predict([], [], [], "0.005"), TypeError);

const input = readFileSync(0, "utf8").trimEnd();
if (process.argv[2] === "track") {
  const {initial, dt, samples} = JSON.parse(input);
  let state = initial;
  for (let i = 1; i < samples.length; ++i) {
    const result = predict(state, samples[i - 1], samples[i], dt);
    assert.equal(result.status, 0);
    state = result.state;
    console.log(JSON.stringify(state));
  }
} else {
  for (const line of input.split("\n")) {
    const fields = line.split("|");
    const x = vector(fields[0]);
    if (fields.length === 1) {
      console.log(words(rotation(x)));
      continue;
    }
    assert.ok(fields.length === 2 || fields.length === 4);
    const {status, state, transform} = fields.length === 2
      ? inject(x, vector(fields[1]))
      : predict(x, vector(fields[1]), vector(fields[2]), fromBits(fields[3]));
    console.log(status);
    console.log(words(state));
    console.log(words(transform));
  }
}
