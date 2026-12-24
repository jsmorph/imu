export async function loadVelocity(bytes) {
  const {instance} = await WebAssembly.instantiate(bytes);
  const x = instance.exports;

  function input(values) {
    const p = x.alloc(BigInt(8 + 8 * values.length));
    const view = new DataView(x.memory.buffer);
    view.setBigUint64(Number(p), BigInt(values.length), true);
    for (let i = 0; i < values.length; i++) {
      view.setFloat64(Number(p) + 8 * (i + 1), values[i], true);
    }
    return p;
  }

  function output(p, length) {
    const view = new DataView(x.memory.buffer);
    if (view.getBigUint64(Number(p), true) !== BigInt(length)) {
      throw new Error("Unexpected result length");
    }
    return Array.from({length}, (_, i) => view.getFloat64(Number(p) + 8 * (i + 1), true));
  }

  return function velocity(arrays, threshold) {
    if (arrays.length !== 8 || typeof threshold !== "number" ||
        arrays.some(a => !Array.isArray(a) || a.some(f => typeof f !== "number"))) {
      throw new TypeError("Expected eight numeric arrays and a threshold");
    }
    if (arrays.reduce((n, a) => n + a.length, 0) > 258) {
      throw new RangeError("Oversized observation");
    }

    const args = arrays.map(input);
    const [s, k, lo, hi, l, h] = x.velocity(...args, threshold);
    const length = s === 0n && k === 1n ? 243 : 0;
    const lower = output(l, length);
    const upper = output(h, length);
    for (const p of [l, h, ...args]) x.release(p);
    if (x.allocCount.value !== x.freeCount.value) throw new Error("Unreleased memory");
    if (x.memory.buffer.byteLength !== 65536) throw new Error("Memory grew beyond one page");
    return {status: Number(s), verdict: Number(k), lo, hi, lower, upper};
  };
}
