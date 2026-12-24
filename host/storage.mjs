import {finish, input, numeric, output} from "./arrays.mjs";

export async function loadStorage(bytes) {
  const module = await WebAssembly.compile(bytes);

  function call(name, count, a, b, scales, limit) {
    numeric(a, count);
    numeric(b, count);
    numeric(scales, 15);
    if (typeof limit !== "number") throw new TypeError("Expected a numerical limit");
    const x = new WebAssembly.Instance(module).exports;
    const args = [a, b, scales].map(v => input(x, v));
    const [status, p] = x[name](...args, limit);
    if (status < 0n || status > 4n) throw new Error("Unknown storage status");
    const values = output(x, p, status ? 0 : count);
    finish(x, [p, ...args]);
    return {status: Number(status), values};
  }

  return {
    correction: (lo, hi, s, t) => call("correction", 18, lo, hi, s, t),
    covariance: (lo, hi, s, t) => call("covariance", 225, lo, hi, s, t),
    transport: (a, p, s, t) => call("transport", 225, a, p, s, t)
  };
}
