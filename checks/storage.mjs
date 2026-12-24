import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {loadStorage} from "../host/storage.mjs";
import {fromBits, vector, words} from "./words.mjs";

const storage = await loadStorage(readFileSync("dist/storage.wasm"));
assert.throws(() => storage.covariance([], [], Array(16).fill(1), 1e-10), RangeError);
for (const line of readFileSync(0, "utf8").trimEnd().split("\n")) {
  const [op, a, b, s, t] = line.split("|");
  assert.ok(Object.hasOwn(storage, op));
  const out = storage[op](vector(a), vector(b), vector(s), fromBits(t));
  console.log(out.status);
  console.log(words(out.values));
}
