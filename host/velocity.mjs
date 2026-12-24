import {finish, input, numeric, output} from "./arrays.mjs";

export async function loadVelocity(bytes) {
  const module = await WebAssembly.compile(bytes);

  return function velocity(arrays, threshold) {
    if (!Array.isArray(arrays) || arrays.length !== 8 || typeof threshold !== "number") {
      throw new TypeError("Expected eight numeric arrays and a threshold");
    }
    let count = 0;
    for (const a of arrays) {
      numeric(a, 258 - count);
      count += a.length;
    }

    const x = new WebAssembly.Instance(module).exports;
    const args = arrays.map(a => input(x, a));
    const [s, k, lo, hi, l, h] = x.velocity(...args, threshold);
    const length = s === 0n && k === 1n ? 243 : 0;
    const lower = output(x, l, length);
    const upper = output(x, h, length);
    finish(x, [l, h, ...args]);
    return {status: Number(s), verdict: Number(k), lo, hi, lower, upper};
  };
}
