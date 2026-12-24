export function numeric(a, count) {
  if (!Array.isArray(a)) throw new TypeError("Expected an array");
  if (a.length > count) throw new RangeError("Oversized input array");
  for (const v of a) {
    if (typeof v !== "number") throw new TypeError("Expected a numeric element");
  }
}

export function input(x, values) {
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

export function output(x, p, length) {
  const view = new DataView(x.memory.buffer);
  if (view.getBigUint64(Number(p), true) !== BigInt(length)) {
    throw new Error("Unexpected result length");
  }
  return Array.from({length}, (_, i) => view.getFloat64(Number(p) + 8 * (i + 1), true));
}

export function finish(x, pointers, pages = 1) {
  for (const p of pointers) x.release(p);
  if (x.allocCount.value !== x.freeCount.value) throw new Error("Unreleased memory");
  if (x.memory.buffer.byteLength !== pages*65536) throw new Error("Unexpected memory size");
}
