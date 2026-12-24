import {finish, input, numeric, output} from "./arrays.mjs";

const stages = [
  [], ["", "invalid-state", "invalid-prior"],
  ["", "invalid-observation", "invalid-prior", "invalid-noise", "innovation-failed", "estimate-failed"],
  ["threshold-overlap", "", "outlier"]
];
const storage = ["", "invalid-input", "arithmetic", "wide", "pivots"];
const motion = ["", "invalid-input", "excess-angle", "invalid-result"];
for (const [label, failures] of [
  ["correction", storage], ["covariance", storage], ["injection", motion],
  ["reset", storage], ["prediction", motion], ["propagation", storage]
]) {
  stages.push(failures.map(s => s && label + "-" + s));
}

export async function loadFusion(bytes) {
  const module = await WebAssembly.compile(bytes);

  function call(name, arrays, limits, scalars) {
    if (!scalars.every(x => typeof x === "number")) throw new TypeError("Expected a number");
    arrays.forEach((a, i) => numeric(a, limits[i]));
    const x = new WebAssembly.Instance(module).exports;
    const args = arrays.map(a => input(x, a));
    const out = x[name](...args, ...scalars);
    if (name === "ready") {
      finish(x, args, 2);
      if (out !== 0n && out !== 1n) throw new Error("Unknown readiness status");
      return Boolean(out);
    }
    const [stage, code, lo, hi, state, prior] = out;
    const reason = stage === 0n && code === 0n ? "accepted" : stages[stage]?.[code];
    if (!reason) throw new Error("Unknown fusion status");
    const result = {
      stage: Number(stage), code: Number(code), reason, lo, hi,
      state: output(x, state, stage ? arrays[0].length : 16),
      prior: output(x, prior, stage ? arrays[1].length : 225)
    };
    finish(x, [state, prior, ...args], 2);
    return result;
  }

  return {
    ready: (x, p) => call("ready", [x, p], [16, 225], []),
    propagate: (x, p, a, b, dt, limit) =>
      call("propagate", [x, p, a, b], [16, 225, 6, 6], [dt, limit]),
    observe: (x, p, g, r, z, n, threshold, limit) =>
      call("observe", [x, p, g, r, z, n], [16, 225, 3, 3, 3, 9], [threshold, limit])
  };
}
