import {horizonUs} from "./replay.mjs";
import {schedule, vector} from "./schedule.mjs";

export function trial(recording, fusion) {
  const clock = schedule(recording);
  const {initial, stepUs, durationUs, gnss, threshold, limit} = recording;
  if (!vector(initial?.state, 16) || !vector(initial.prior, 225) ||
      !fusion.ready(initial.state, initial.prior)) throw new Error("Invalid initial estimate");
  if (!Number.isFinite(threshold) || threshold < 0 ||
      !Number.isFinite(limit) || limit < 0 || limit >= 1) throw new Error("Invalid trial limit");

  const trace = [], epochs = [];
  let {state, prior} = initial;
  let last;
  let stop = null;
  for (let us = 0; us <= durationUs; us += stepUs) {
    const availableUs = us + horizonUs;
    const current = clock.sample(us);
    if (current.reason) {
      stop = {measuredUs: us, availableUs, reason: current.reason};
      break;
    }
    if (last) {
      const change = fusion.propagate(state, prior, last, current.data, stepUs / 1e6, limit);
      if (change.stage) {
        stop = {measuredUs: us, availableUs, reason: change.reason};
        break;
      }
      ({state, prior} = change);
    }

    const fix = clock.observation(us);
    if (fix) {
      const prediction = {state, prior};
      if (fix.reason) {
        epochs.push({...fix, prediction});
      } else {
        const z = fix.mmPerSec.map(v => v / 1000);
        const change = fusion.observe(state, prior, current.data.slice(0, 3), gnss.arm,
                                      z, fix.noise, threshold, limit);
        const {stage, code, lo, hi, reason} = change;
        const distance = stage === 0 || stage >= 3 ? [lo, hi] : null;
        epochs.push({...fix, prediction, stage, code, reason, distance});
        ({state, prior} = change);
      }
    }
    trace.push({measuredUs: us, availableUs, sample: current.sample, state, prior});
    last = current.data;
  }
  return {trace, epochs, stop, discarded: clock.discarded};
}
