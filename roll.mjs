import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {loadFusion} from "./host/fusion.mjs";
import {trial} from "./host/trial.mjs";

const [file, flag] = process.argv.slice(2);
if (!file || (flag && flag !== "--json" && flag !== "--series") || process.argv.length > 4) {
  throw new Error("Usage: node roll.mjs recording.json [--json|--series]");
}
const input = readFileSync(file === "-" ? 0 : file);
const recording = JSON.parse(input.toString("utf8"));
const bytes = readFileSync(new URL("./dist/fusion.wasm", import.meta.url));
const fusion = await loadFusion(bytes);
const report = trial(recording, fusion);
if (flag) {
  if (flag === "--series") {
    if (10000 % recording.stepUs) throw new Error("Sample times omit a 100 Hz epoch");
    report.trace = report.trace.filter(row => row.measuredUs % 10000 === 0);
  }
  const digest = data => createHash("sha256").update(data).digest("hex");
  const intervalUs = flag === "--series" ? 10000 : recording.stepUs;
  console.log(JSON.stringify({format: "synthetic-estimate-v1", intervalUs,
    recordingSha256: digest(input), fusionSha256: digest(bytes), ...report}));
} else {
  console.log("Synthetic roll   Times in s   Down velocity and model standard deviation in m/s");
  console.log("Epoch  Available  Predicted  Updated    Std dev   Upper q (rounded)   Decision");
  for (const e of report.epochs) {
    const row = report.trace[e.measuredUs / recording.stepUs];
    const q = e.distance ? e.distance[1].toFixed(6) : "unavailable";
    console.log((e.measuredUs/1e6).toFixed(3), (e.availableUs/1e6).toFixed(3).padStart(9),
      e.prediction.state[5].toFixed(6).padStart(10), row.state[5].toFixed(6).padStart(10),
      Math.sqrt(row.prior[80]).toFixed(6).padStart(10), q.padStart(18), " ", e.reason);
  }
  for (const item of report.discarded) {
    const name = item.packet === undefined ? "IMU sample " + item.sample : "Packet " + item.packet;
    console.log(name, item.reason);
  }
  if (report.stop) console.log("Stopped at", report.stop.measuredUs/1e6, "s", report.stop.reason);
  const final = report.trace.at(-1);
  if (final) {
    console.log("Last estimate at", final.measuredUs/1e6, "s");
    console.log("Position N/E/D (m)", final.state.slice(0, 3).map(x => x.toFixed(5)).join(" "));
    console.log("Velocity N/E/D (m/s)", final.state.slice(3, 6).map(x => x.toFixed(5)).join(" "));
  }
}
