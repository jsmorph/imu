const weekMs = 604800000;

function checksum(frame) {
  let a = 0, b = 0;
  for (let i = 2; i < frame.length - 2; i++) {
    a = (a + frame[i]) & 255;
    b = (b + a) & 255;
  }
  return frame.at(-2) === a && frame.at(-1) === b;
}

export function decode(hex) {
  if (typeof hex !== "string" || hex.length > 200 || hex.length < 16 ||
      hex.length % 2 || !/^[0-9a-f]+$/i.test(hex)) return {error: "bad-frame"};
  const frame = Buffer.from(hex, "hex");
  if (frame[0] !== 0xb5 || frame[1] !== 0x62) return {error: "bad-sync"};
  const id = frame[3];
  if (frame[2] !== 1 || (id !== 7 && id !== 0x36)) return {error: "wrong-message"};
  const length = id === 7 ? 92 : 64;
  if (frame.length !== length + 8 || frame.readUInt16LE(4) !== length) {
    return {error: "bad-length"};
  }
  if (!checksum(frame)) return {error: "bad-checksum"};
  const data = frame.subarray(6, -2);
  const towMs = data.readUInt32LE(0);
  if (towMs >= weekMs) return {error: "bad-time-of-week"};
  if (id === 7) {
    const mmPerSec = [48, 52, 56].map(i => data.readInt32LE(i));
    return {type: "pvt", towMs, mmPerSec, valid: data[20] === 3 && (data[21] & 1) === 1};
  }
  const [nn, ne, nd, ee, ed, dd] = [40, 44, 48, 52, 56, 60].map(i => data.readFloatLE(i));
  return {type: "cov", towMs, noise: [nn, ne, nd, ne, ee, ed, nd, ed, dd],
          valid: data[4] === 0 && data[6] === 1};
}
