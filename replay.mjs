import {readFileSync} from "node:fs";
import {loadVelocity} from "./host/velocity.mjs";
import {replay} from "./host/replay.mjs";

const [file, option] = process.argv.slice(2);
if (!file || (option && option !== "--json") || process.argv.length > 4) {
  throw new Error("Usage: node replay.mjs recording.json [--json]");
}
const run = await loadVelocity(readFileSync(new URL("./dist/velocity.wasm", import.meta.url)));
const report = replay(JSON.parse(readFileSync(file === "-" ? 0 : file, "utf8")), run);
if (option === "--json") {
  console.log(JSON.stringify(report));
} else {
  for (const entry of report.epochs) {
    const {receiver, boot, week, towMs, reason, result} = entry;
    const line = [receiver + "/" + boot, "GPS " + week + "/" + towMs + " ms", reason];
    if (entry.delaysUs) line.push("PVT/COV delays " + entry.delaysUs.join("/") + " us");
    if (result?.status === 0) line.push("distance [" + result.lo + ", " + result.hi + "]");
    console.log(line.join("  "));
    if (result?.verdict === 1) {
      const bounds = [15, 16, 17].map(i => "[" + result.lower[i] + ", " + result.upper[i] + "]");
      console.log("  velocity N/E/D (m/s)  " + bounds.join("  "));
    }
  }
  for (const {packet, reason} of report.discarded) console.log("Packet", packet, reason);
}
