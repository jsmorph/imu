"""Compare the recursive roll with a separate estimate driven by the same samples."""
import argparse
import json
import math
import struct
import subprocess

from fixture import packets_at
from motion import flatten, reference_reset, reference_step, rotation
from reference import matrix, mul, reference, transpose
from roll import DURATION, FIRST, PERIOD, STEP, recording
from wing import station


def replay(log, mode="--json"):
    result = subprocess.run(["node", "roll.mjs", "-", mode], check=True, text=True,
                            input=json.dumps(log, allow_nan=False), stdout=subprocess.PIPE)
    return json.loads(result.stdout)


def transform(state, p, t):
    length = math.hypot(*state[6:10])
    state[6:10] = [v/length for v in state[6:10]]
    m = mul(mul(t, p), transpose(t))
    return state, [[.5*(a+b) for a, b in zip(row, col, strict=True)]
                   for row, col in zip(m, transpose(m), strict=True)]


def scaled(p, reference):
    units = [math.sqrt(row[i]) for i, row in enumerate(reference)]
    return [[(p[i][j]-reference[i][j])/(units[i]*units[j]) for j in range(15)]
            for i in range(15)]


def difference(row, x, p):
    y = row["state"]
    b = matrix(row["prior"], 15)
    if len(y) != 16 or b != transpose(b):
        raise AssertionError("State length or covariance symmetry")
    distances = [math.dist(x[i:j], y[i:j]) for i, j in [(0, 3), (3, 6), (6, 10), (10, 13), (13, 16)]]
    distances[2] *= 2
    distances.append(max(abs(v) for v in flatten(scaled(b, p))))
    if not all(d < 1e-9 for d in distances):
        raise AssertionError(distances)
    return distances


def noise():
    nn, ne, nd, ee, ed, dd = struct.unpack("<6f", struct.pack(
        "<6f", .0064, .0005, -.0002, .0064, .0001, .0144))
    return [nn, ne, nd, ne, ee, ed, nd, ed, dd]


def compare(flex_speed, wing=4):
    log = recording(flex_speed=flex_speed, wing=wing)
    report = replay(log)
    if report["stop"] or report["discarded"]:
        raise AssertionError((report["stop"], report["discarded"]))
    epochs = report["epochs"]
    if [e["measuredUs"] for e in epochs] != list(range(FIRST, DURATION+1, PERIOD)):
        raise AssertionError("Missing or repeated epoch")
    x, p = log["initial"]["state"], matrix(log["initial"]["prior"], 15)
    worst = [0.]*6
    samples = [sample["data"] for sample in log["samples"]]
    times = range(0, DURATION+1, STEP)
    for i, (us, row) in enumerate(zip(times, report["trace"], strict=True)):
        if (row["measuredUs"], row["availableUs"], row["sample"]) != (us, us+250000, i):
            raise AssertionError(("sample times", us))
        if i:
            x, t = reference_step(x, samples[i-1], samples[i], STEP/1e6)
            x, p = transform(x, p, t)
        if us >= FIRST and (us-FIRST) % PERIOD == 0:
            e = epochs[(us-FIRST)//PERIOD]
            worst = list(map(max, worst, difference(e["prediction"], x, p)))
            mm = [round(1000*v) for v in station(us/1e6, wing, flex_speed)[1]]
            if (e["reason"], e["mmPerSec"], e["noise"]) != ("accepted", mm, noise()):
                raise AssertionError((us, e["reason"], mm))
            q, vs = reference([x[3:6], flatten(rotation(x[6:10])), samples[i][:3], x[10:13],
                               [0, wing, 0], [v/1000 for v in mm], flatten(p), noise()])
            lo, hi = e["distance"]
            if not (lo <= hi <= log["threshold"] and abs(float(q)-hi) < 1e-8):
                raise AssertionError((us, float(q), lo, hi))
            x, t = reference_reset(x, list(map(float, vs[:18])))
            x, p = transform(x, matrix(list(map(float, vs[18:])), 15), t)
        worst = list(map(max, worst, difference(row, x, p)))
    print("Wing station and peak local speed", wing, flex_speed,
          "maximum differences in position, velocity, twice quaternion distance,",
          "gyro bias, accelerometer bias, and scaled covariance", *worst)
    return report


def faults(baseline):
    log = recording()
    first, second, third, fourth = baseline["epochs"][:4]
    packets = log["packets"]
    pvt = packets[first["packets"][0]]
    log["packets"].append(dict(pvt, receivedUs=first["availableUs"]+1))
    later = replay(log, "--series")
    if (later["epochs"] != baseline["epochs"] or later["trace"] != baseline["trace"][::2]
            or later["discarded"] != [{"packet": len(packets)-1, "reason": "late"}]):
        raise AssertionError("Late duplicate changed a decision or the 100 Hz series")
    at = first["availableUs"]
    prefix = {**log, "recordedThroughUs": at}
    for kind in ["packets", "samples"]:
        prefix[kind] = [r for r in log[kind] if r["receivedUs"] <= at]
    closed = replay(prefix)
    if (closed["epochs"] != [first] or closed["trace"] != baseline["trace"][:FIRST//STEP+1]
            or closed["stop"]["reason"] != "pending"):
        raise AssertionError("A future arrival changed the closed prefix")
    log["packets"][-1]["receivedUs"] -= 1
    packets[second["packets"][0]]["receivedUs"] = second["availableUs"]+1
    src = {key: third[key] for key in ("receiver", "boot", "week")}
    packets[third["packets"][0]] = packets_at(
        src, third["towMs"], third["measuredUs"], [0, 0, 0], 15000, 20000)[0]
    log["packets"].sort(key=lambda p: p["receivedUs"])
    log["recordedThroughUs"] = fourth["availableUs"]
    short = replay(log)
    reasons = [e["reason"] for e in short["epochs"]]
    if reasons != ["duplicate-packet", "missing-pvt", "outlier", "accepted"]:
        raise AssertionError(reasons)
    for e in short["epochs"][:3]:
        row = short["trace"][e["measuredUs"]//STEP]
        if any(row[k] != e["prediction"][k] for k in ("state", "prior")):
            raise AssertionError(("withheld observation changed estimate", e["measuredUs"]))
    if short["stop"]["reason"] != "pending" or short["trace"][-1]["measuredUs"] != fourth["measuredUs"]:
        raise AssertionError(short["stop"])

    for failure in ["missing-sample", "prediction-excess-angle", "propagation-wide"]:
        bad = recording()
        if failure == "missing-sample":
            del bad["samples"][1]
        elif failure == "prediction-excess-angle":
            bad["samples"][1]["data"][0] = 600
        else:
            bad["limit"] = 0
        stopped = replay(bad)
        if (stopped["stop"] != dict(measuredUs=STEP, availableUs=STEP+250000, reason=failure)
                or stopped["epochs"] or stopped["trace"] != baseline["trace"][:1]):
            raise AssertionError((failure, stopped["stop"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--placements", action="store_true")
    options = parser.parse_args()
    for station_m in ([4, 1, -1, -4] if options.placements else [4]):
        rigid = compare(0, station_m)
        moving = compare(.25, station_m)
        if station_m == 4:
            faults(rigid)
        for result in (rigid, moving):
            print("Down velocity at 2 s, next sample, next fix prediction, and 4 s (m/s)",
                  result["trace"][FIRST//STEP]["state"][5],
                  result["trace"][FIRST//STEP+1]["state"][5],
                  result["epochs"][1]["prediction"]["state"][5],
                  result["trace"][-1]["state"][5])
