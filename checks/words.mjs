const word = new DataView(new ArrayBuffer(8));

export function fromBits(s) {
  word.setBigUint64(0, BigInt(s), true);
  return word.getFloat64(0, true);
}

export function bits(x) {
  word.setFloat64(0, x, true);
  return word.getBigUint64(0, true).toString();
}

export function vector(s) {
  return s ? s.split(",").map(fromBits) : [];
}

export function words(a) {
  return "[" + a.map(bits).join(",") + "]";
}
