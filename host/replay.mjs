import {decode} from "./ubx.mjs";

export const horizonUs = 250000;
const failures = ["", "invalid-observation", "invalid-prior", "invalid-noise",
                  "innovation-failed", "estimate-failed"];
const verdicts = ["threshold-overlap", "accepted", "outlier"];
const index = (week, tow) => week + "/" + tow;
export const count = n => Number.isSafeInteger(n) && n >= 0;

export function identity(a) {
  return a && typeof a.receiver === "string" && /^[\w.-]{1,64}$/.test(a.receiver) &&
    count(a.boot) && count(a.week);
}

function prepare(p, i) {
  if (!identity(p) || !count(p.towMs) || p.towMs >= 604800000 || !count(p.measuredUs)) {
    throw new Error("Invalid prediction time or receiver at index " + i);
  }
  return {p, id: {receiver: p.receiver, boot: p.boot, week: p.week,
                  towMs: p.towMs, measuredUs: p.measuredUs}};
}

function checkClock(slots) {
  const ordered = slots.filter(s => !s.conflict && s.p.clockValid === true)
    .sort((a, b) => a.p.week - b.p.week || a.p.towMs - b.p.towMs);
  let latest = -Infinity;
  for (const slot of ordered) {
    if (slot.p.measuredUs <= latest) slot.inconsistent = true;
    latest = Math.max(latest, slot.p.measuredUs);
  }
  let earliest = Infinity;
  for (const slot of ordered.reverse()) {
    if (slot.p.measuredUs >= earliest) slot.inconsistent = true;
    earliest = Math.min(earliest, slot.p.measuredUs);
  }
}

function assign(packet, byTime) {
  if (!identity(packet) || !count(packet.receivedUs)) return "invalid-packet-metadata";
  const msg = decode(packet.ubx);
  if (msg.error) return msg.error;
  const slot = byTime.get(index(packet.week, msg.towMs));
  if (!slot) return "no-prediction";
  const {p} = slot;
  if (p.receiver !== packet.receiver) return "wrong-receiver";
  if (p.boot !== packet.boot) return "wrong-boot";
  if (slot[msg.type]) {
    slot.duplicate = true;
    return "duplicate-" + msg.type;
  }
  slot[msg.type] = {...msg, delayUs: packet.receivedUs - p.measuredUs};
}

export function pairIssue({duplicate, pvt, cov}) {
  if (duplicate) return "duplicate-packet";
  if (!pvt || !cov) return !pvt && !cov ? "missing-pair" : !pvt ? "missing-pvt" : "missing-cov";
  if (pvt.delayUs < 0 || cov.delayUs < 0) return "before-measurement";
  if (Math.max(pvt.delayUs, cov.delayUs) > horizonUs) return "late";
  if (!pvt.valid) return "invalid-fix";
  if (!cov.valid) return "invalid-velocity-covariance";
}

function evaluate(slot, velocity, mounts) {
  const {p, id, pvt, cov} = slot;
  const retain = reason => ({...id, reason});
  if (slot.conflict) return retain("duplicate-prediction");
  if (p.clockValid !== true) return retain("invalid-clock");
  if (slot.inconsistent) return retain("inconsistent-clock");
  const issue = pairIssue(slot);
  if (issue) return retain(issue);

  if (mounts !== undefined && !Object.hasOwn(mounts, p.receiver)) return retain("missing-mount");
  const r = mounts === undefined ? p.r : mounts[p.receiver];
  if (!Array.isArray(r) || r.length !== 3 || !r.every(Number.isFinite)) return retain("invalid-mount");
  if (mounts !== undefined && p.r !== undefined &&
      (!Array.isArray(p.r) || p.r.length !== 3 || r.some((x, i) => x !== p.r[i]))) {
    return retain("mount-mismatch");
  }

  const z = pvt.mmPerSec.map(v => v / 1000);
  const arrays = [p.v, p.R, p.g, p.b, r, z, p.prior, cov.noise];
  const lengths = [3, 9, 3, 3, 3, 3, 225, 9];
  if (arrays.some((a, i) => !Array.isArray(a) || a.length !== lengths[i] ||
        a.some(x => typeof x !== "number")) || typeof p.threshold !== "number") {
    return retain("malformed-prediction");
  }
  const result = velocity(arrays, p.threshold);
  const reason = result.status ? failures[result.status] : verdicts[result.verdict];
  if (!reason) throw new Error("Unknown velocity result");
  return {...id, reason, mmPerSec: pvt.mmPerSec, delaysUs: [pvt.delayUs, cov.delayUs], result};
}

export function replay(recording, velocity) {
  if (recording?.version !== 1 || !Array.isArray(recording.predictions) ||
      !Array.isArray(recording.packets)) throw new Error("Expected a version 1 recording");
  const {mounts} = recording;
  if (mounts !== undefined && (!mounts || typeof mounts !== "object" || Array.isArray(mounts))) {
    throw new Error("Invalid receiver mounts");
  }
  const slots = recording.predictions.map(prepare);
  const byTime = new Map();
  for (const slot of slots) {
    const key = index(slot.p.week, slot.p.towMs);
    const previous = byTime.get(key);
    if (previous) previous.conflict = slot.conflict = true;
    byTime.set(key, slot);
  }
  checkClock(slots);
  const discarded = [];
  for (const [packet, value] of recording.packets.entries()) {
    const reason = assign(value, byTime);
    if (reason) discarded.push({packet, reason});
  }
  return {epochs: slots.map(slot => evaluate(slot, velocity, mounts)), discarded};
}
