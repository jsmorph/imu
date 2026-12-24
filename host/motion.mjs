import {finish, input, numeric, output} from "./arrays.mjs";

export async function loadMotion(bytes) {
  const module = await WebAssembly.compile(bytes);

  function rotation(state) {
    numeric(state, 16);
    const x = new WebAssembly.Instance(module).exports;
    const arg = input(x, state);
    const p = x.rotation(arg);
    const view = new DataView(x.memory.buffer);
    const n = view.getBigUint64(Number(p), true);
    if (n !== 0n && n !== 9n) throw new Error("Unexpected rotation length");
    const result = output(x, p, Number(n));
    finish(x, [p, arg]);
    return result;
  }

  function step(name, inputs, scalars) {
    const x = new WebAssembly.Instance(module).exports;
    const args = inputs.map(a => input(x, a));
    const [status, state, matrix] = x[name](...args, ...scalars);
    if (status < 0n || status > 3n) throw new Error("Unknown motion status");
    const result = {
      status: Number(status),
      state: output(x, state, status ? 0 : 16),
      transform: output(x, matrix, status ? 0 : 225)
    };
    finish(x, [state, matrix, ...args]);
    return result;
  }

  function predict(state, first, last, dt) {
    numeric(state, 16);
    numeric(first, 6);
    numeric(last, 6);
    if (typeof dt !== "number") throw new TypeError("Expected an interval in seconds");
    return step("predict", [state, first, last], [dt]);
  }

  function inject(state, correction) {
    numeric(state, 16);
    numeric(correction, 18);
    return step("inject", [state, correction], []);
  }

  return {rotation, predict, inject};
}
