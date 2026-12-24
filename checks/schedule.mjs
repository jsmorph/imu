import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {decode} from "../host/ubx.mjs";
import {schedule} from "../host/schedule.mjs";

const log = JSON.parse(readFileSync(0, "utf8"));
const t = 2000000, deadline = 2250000;
const original = schedule(log);
const first = original.observation(t);
const next = original.observation(t + 200000);
assert.equal(first.week, 2450);
assert.equal(first.towMs, 604799900);
assert.equal(next.week, 2451);
assert.equal(next.towMs, 100);
assert.equal(first.availableUs, deadline);
assert.deepEqual(first.delaysUs, [220000, 20000]);
assert.deepEqual(first.mmPerSec, [50000, 0, 1047]);
assert.deepEqual(next.mmPerSec, [50000, -53, 1025]);
assert.deepEqual(original.discarded, []);

const packet = log.packets[first.packets[0]];
function replace(fields) {
  return schedule({...log, packets: log.packets.map(p => p === packet ? {...p, ...fields} : p)});
}

function duplicate(receivedUs) {
  return schedule({...log, packets: [...log.packets, {...packet, receivedUs}]});
}

const exact = replace({receivedUs: deadline});
assert.deepEqual(exact.observation(t).delaysUs, [250000, 20000]);
const late = replace({receivedUs: deadline + 1});
assert.equal(late.observation(t).reason, "missing-pvt");
assert.deepEqual(late.discarded, [{packet: first.packets[0], reason: "late"}]);
assert.equal(duplicate(deadline).observation(t).reason, "duplicate-packet");
const after = duplicate(deadline + 1);
assert.deepEqual(after.observation(t), first);
assert.deepEqual(after.discarded, [{packet: log.packets.length, reason: "late"}]);
assert.equal(replace({receivedUs: t-1}).observation(t).reason, "before-measurement");

for (const [fields, reason] of [[{boot: 2}, "wrong-boot"], [{receiver: "B"}, "wrong-receiver"],
                                [{week: next.week}, "unscheduled"]]) {
  const changed = replace(fields);
  assert.equal(changed.observation(t).reason, "missing-pvt");
  assert.deepEqual(changed.discarded, [{packet: first.packets[0], reason}]);
  assert.deepEqual(changed.observation(t + 200000), next);
}

function prefix(recordedThroughUs) {
  const arrived = p => p.receivedUs <= recordedThroughUs;
  return schedule({...log, recordedThroughUs, samples: log.samples.filter(arrived),
                   packets: log.packets.filter(arrived)});
}

assert.equal(prefix(deadline-1).observation(t).reason, "pending");
const atDeadline = prefix(deadline);
assert.deepEqual(atDeadline.observation(t), first);
assert.equal(atDeadline.observation(t+200000).reason, "pending");
assert.deepEqual(atDeadline.sample(t), original.sample(t));
assert.equal(atDeadline.sample(t+5000).reason, "pending");

const sample = log.samples.find(s => s.measuredUs === t);
function withCopy(receivedUs) {
  return schedule({...log, samples: [...log.samples, {...sample, receivedUs}]}).sample(t);
}

assert.equal(withCopy(deadline).reason, "duplicate-sample");
assert.deepEqual(withCopy(deadline+1), original.sample(t));
assert.equal(schedule({...log, samples: log.samples.filter(s => s !== sample)})
  .sample(t).reason, "missing-sample");

function invalid(p) {
  const bytes = Buffer.from(p.ubx, "hex");
  const isPvt = bytes[3] === 7;
  bytes[6 + (isPvt ? 21 : 6)] = 0;
  let a = 0, b = 0;
  for (const x of bytes.subarray(2, -2)) {
    a = (a + x) & 255;
    b = (b + a) & 255;
  }
  bytes.set([a, b], bytes.length - 2);
  return {...p, ubx: bytes.toString("hex")};
}

function deadlineTrials() {
  const trials = [];
  function compare(packets, through = deadline + 1, target = first) {
    const measured = target.measuredUs;
    const obs = schedule({...log, packets, samples: [], recordedThroughUs: through}).observation(measured);
    const status = !obs.reason ? "eligible" : obs.reason === "pending" ? "pending" : "withheld";
    const {receiver, boot} = log.gnss;
    const key = {receiver, boot, week: target.week, tow: target.towMs};
    const records = packets.map(({ubx, receiver, boot, week, receivedUs}, data) => {
      const {type, valid, towMs, error} = decode(ubx);
      assert.equal(error, undefined);
      return {key: {receiver, boot, week, tow: towMs}, kind: type, valid, arrival: receivedUs, data};
    });
    trials.push({epoch: {key, t: measured, delay: deadline - t, through}, records,
                 status, packets: status === "eligible" ? obs.packets : []});
  }
  const [pvt, cov] = first.packets.map(i => log.packets[i]);
  const arrivals = [t - 1, t, deadline, deadline + 1];
  for (const through of [deadline - 1, deadline, deadline + 1])
    for (const u of arrivals) for (const v of arrivals)
      compare([{...pvt, receivedUs: u}, {...cov, receivedUs: v}], through);
  for (const [p, q] of [[pvt, cov], [cov, pvt]]) {
    compare([p]);
    compare([invalid(p), q]);
    for (const receivedUs of arrivals) compare([p, q, {...p, receivedUs}]);
    for (const tag of [{receiver: "B"}, {boot: 2}, {week: next.week}]) {
      compare([{...p, ...tag}, q]);
      compare([{...p, ...tag}, q, p]);
    }
  }
  for (const target of [first, next]) {
    compare(log.packets, log.recordedThroughUs, target);
    compare(log.packets.slice().reverse(), log.recordedThroughUs, target);
  }
  return trials;
}

if (process.argv[2] === "--cases") console.log(JSON.stringify(deadlineTrials()));
