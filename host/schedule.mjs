import {count, horizonUs, identity, pairIssue} from "./replay.mjs";
import {decode} from "./ubx.mjs";

const weekMs = 604800000;

export function vector(a, n) {
  return Array.isArray(a) && a.length === n && Array.from(a).every(Number.isFinite);
}

export function schedule(recording) {
  if (recording?.format !== "synthetic-roll-v1") throw new Error("Expected a synthetic roll");
  const {origin, gnss, durationUs, stepUs, recordedThroughUs, packets, samples} = recording;
  if (!count(origin?.week) || !count(origin.towMs) || origin.towMs >= weekMs ||
      !count(durationUs) || !count(durationUs + horizonUs) || !count(recordedThroughUs) ||
      !count(stepUs) || stepUs === 0 || stepUs > 5000 || durationUs % stepUs ||
      !Array.isArray(samples) || !Array.isArray(packets)) throw new Error("Invalid trial clock");
  const lastWeek = origin.week + Math.floor((origin.towMs + durationUs/1000)/weekMs);
  if (!count(lastWeek) || !identity({...gnss, week: origin.week}) ||
      !vector(gnss.arm, 3) || !count(gnss.firstUs) || gnss.firstUs % stepUs ||
      !count(gnss.periodUs) || !gnss.periodUs || gnss.periodUs % stepUs ||
      gnss.firstUs % 1000 || gnss.periodUs % 1000) throw new Error("Invalid GNSS schedule");

  const discarded = [], imu = new Map(), pairs = new Map();
  const due = us => us >= gnss.firstUs && (us - gnss.firstUs) % gnss.periodUs === 0;
  const closed = us => us + horizonUs <= recordedThroughUs;

  function assignPacket(p, packet) {
    if (!identity(p) || !count(p.receivedUs)) return "invalid-packet-metadata";
    if (p.receivedUs > recordedThroughUs) return "after-recording";
    if (p.receiver !== gnss.receiver) return "wrong-receiver";
    if (p.boot !== gnss.boot) return "wrong-boot";
    const msg = decode(p.ubx);
    if (msg.error) return msg.error;
    const us = ((p.week - origin.week)*weekMs + msg.towMs - origin.towMs)*1000;
    if (!count(us) || us > durationUs || !due(us)) return "unscheduled";
    const delayUs = p.receivedUs - us;
    if (delayUs > horizonUs) return "late";
    if (!closed(us)) return "pending";
    if (!pairs.has(us)) pairs.set(us, {});
    const pair = pairs.get(us);
    if (delayUs < 0) {
      pair.early = true;
      return "before-measurement";
    }
    if (pair[msg.type]) {
      pair.duplicate = true;
      return "duplicate-" + msg.type;
    }
    pair[msg.type] = {...msg, packet, delayUs};
  }

  function assignSample(s, sample) {
    if (!count(s?.measuredUs) || !count(s.receivedUs)) return "invalid-sample-metadata";
    const us = s.measuredUs;
    if (s.receivedUs > recordedThroughUs) return "after-recording";
    if (us > durationUs || us % stepUs) return "unscheduled";
    if (s.receivedUs > us + horizonUs) return "late";
    if (!closed(us)) return "pending";
    if (imu.has(us)) {
      imu.set(us, {reason: "duplicate-sample"});
      return "duplicate-sample";
    }
    const reason = s.receivedUs < us ? "before-measurement" :
      !vector(s.data, 6) ? "invalid-sample" : null;
    imu.set(us, {reason, sample, data: s.data});
    return reason;
  }

  for (const [packet, p] of packets.entries()) {
    const reason = assignPacket(p, packet);
    if (reason) discarded.push({packet, reason});
  }
  for (const [sample, s] of samples.entries()) {
    const reason = assignSample(s, sample);
    if (reason) discarded.push({sample, reason});
  }

  function observation(us) {
    if (!due(us)) return null;
    const time = origin.towMs + us/1000;
    const id = {receiver: gnss.receiver, boot: gnss.boot, week: origin.week + Math.floor(time/weekMs),
                towMs: time % weekMs, measuredUs: us, availableUs: us + horizonUs};
    if (!closed(us)) return {...id, reason: "pending"};
    const pair = pairs.get(us) ?? {};
    const reason = pair.early ? "before-measurement" : pairIssue(pair);
    const {pvt, cov} = pair;
    const record = {...id, packets: [pvt?.packet ?? null, cov?.packet ?? null]};
    if (reason) return {...record, reason};
    return {...record, delaysUs: [pvt.delayUs, cov.delayUs], mmPerSec: pvt.mmPerSec,
            noise: cov.noise};
  }

  function sample(us) {
    if (!closed(us)) return {reason: "pending"};
    return imu.get(us) ?? {reason: "missing-sample"};
  }

  return {observation, sample, discarded};
}
