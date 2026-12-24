export async function loadVelocity(bytes) {
  const module = await WebAssembly.compile(bytes);

  function input(x, values) {
    const p = x.alloc(BigInt(8 + 8 * values.length));
    const view = new DataView(x.memory.buffer);
    view.setBigUint64(Number(p), BigInt(values.length), true);
    for (let i = 0; i < values.length; i++) {
      const offset = Number(p) + 8 * (i + 1);
      if (Number.isNaN(values[i])) view.setBigUint64(offset, 0x7ff8000000000000n, true);
      else view.setFloat64(offset, values[i], true);
    }
    return p;
  }

  function output(x, p, length) {
    const view = new DataView(x.memory.buffer);
    if (view.getBigUint64(Number(p), true) !== BigInt(length)) {
      throw new Error("Unexpected result length");
    }
    return Array.from({length}, (_, i) => view.getFloat64(Number(p) + 8 * (i + 1), true));
  }

  return function velocity(arrays, threshold) {
    if (!Array.isArray(arrays) || arrays.length !== 8 || typeof threshold !== "number") {
      throw new TypeError("Expected eight numeric arrays and a threshold");
    }
    let count = 0;
    for (const a of arrays) {
      if (!Array.isArray(a)) throw new TypeError("Expected an array");
      count += a.length;
      if (count > 258) throw new RangeError("Oversized observation");
      for (const v of a) {
        if (typeof v !== "number") throw new TypeError("Expected a numeric element");
      }
    }

    const x = new WebAssembly.Instance(module).exports;
    const args = arrays.map(a => input(x, a));
    const [s, k, lo, hi, l, h] = x.velocity(...args, threshold);
    const length = s === 0n && k === 1n ? 243 : 0;
    const lower = output(x, l, length);
    const upper = output(x, h, length);
    for (const p of [l, h, ...args]) x.release(p);
    if (x.allocCount.value !== x.freeCount.value) throw new Error("Unreleased memory");
    if (x.memory.buffer.byteLength !== 65536) throw new Error("Memory grew beyond one page");
    return {status: Number(s), verdict: Number(k), lo, hi, lower, upper};
  };
}
