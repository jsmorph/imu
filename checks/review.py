"""Reproduce the numerical and replay examples in the design review."""
import math
from fractions import Fraction

from fixture import turn_recording
from reference import (add, check_posterior, inverse3, joseph, matrix, mul, observation,
                       reference, transpose)
from replay import replay
from run import diagonal, encode, parse, recorded_turn, run, turn, value, verify
from wing import inertial, station


def compute(args, threshold=16.266):
    data = "|".join(encode(args, threshold)) + "\n"
    return parse(run(["node", "checks/wasm.mjs", "dist/velocity.wasm"], data))


def observe(args, verdict, threshold=16.266):
    result = compute(args, threshold)
    verify(args, threshold, result, (0, verdict))
    _, _, lo, hi, lower, upper = result
    return value(lo), value(hi), list(map(value, lower)), list(map(value, upper))


def wing():
    _, rotation, _, bias, _, _, prior, noise = turn()
    gyro, _ = inertial(2)
    _, velocity = station(2, 0, 0)
    print("station_m case measured_down_mps distance_squared corrected_down_mps")
    for y in (-4, 4):
        for name, offset, extra, verdict in [
            ("fixed", y, 0, 1), ("omitted", 0, 0, 2), ("reversed", -y, 0, 2),
            ("moving", y, .25, 1)
        ]:
            _, antenna = station(2, y, extra)
            measured = [round(1000*x)/1000 for x in antenna]
            args = [velocity, rotation, gyro, bias, [0, offset, 0], measured, prior, noise]
            lo, hi, lower, upper = observe(args, verdict)
            corrected = f"{(lower[17] + upper[17]) / 2:.7f}" if lower else "withheld"
            print(y, name, measured[2], f"{(lo + hi) / 2:.8g}", corrected)


def covariance_bound(args, lower, upper):
    pairs = list(zip(map(Fraction, lower[18:]), map(Fraction, upper[18:]), strict=True))
    midpoint = [float((a+b)/2) for a, b in pairs]
    radius = [max(m-a, b-m) for (a, b), m in zip(pairs, map(Fraction, midpoint), strict=True)]
    scale = [Fraction(math.sqrt(x)) for x in args[6][::16]]
    bound = midpoint.copy()
    for i in range(15):
        row = sum(radius[15*i+j] * scale[i] / scale[j] for j in range(15))
        total = Fraction(midpoint[16*i]) + row
        nearest = float(total)
        bound[16*i] = nearest if nearest >= total else math.nextafter(nearest, math.inf)

    _, output = reference(args)
    exact = matrix(output[18:], 15)
    difference = add(matrix(list(map(Fraction, bound)), 15), exact, -1)
    check_posterior(difference)
    excess = max(difference[i][i]/exact[i][i] for i in range(15))
    return bound, excess


def gain_comparison(args):
    _, p, h, noise, _ = observation(args)
    c = mul(p, transpose(h))
    s = add(mul(h, c), noise)
    check_posterior(s)
    k = mul(c, inverse3(s))
    rounded = [[Fraction(float(x)) for x in row] for row in k]
    optimum = add(p, mul(k, transpose(c)), -1)
    candidate = joseph(p, h, noise, rounded)
    error = add(rounded, k, -1)
    excess = add(candidate, optimum, -1)
    if excess != mul(mul(error, s), transpose(error)):
        raise AssertionError("Rounded gain violates the covariance identity")

    growth = max(excess[i][i] / optimum[i][i] for i in range(len(p)))
    stored, axis = min((Fraction(float(candidate[i][i])) / optimum[i][i] - 1, i)
                       for i in range(len(p)))
    return float(growth), float(stored), axis


def rounding():
    for name, _, args, threshold in recorded_turn(turn_recording()):
        _, _, lower, upper = observe(args, 1, threshold)
        _, excess = covariance_bound(args, lower, upper)
        print("Recorded turn", name, "maximum relative variance increase", float(excess))
        growth, change, axis = gain_comparison(args)
        print("Rounded gain maximum relative increase", growth,
              "after storage minimum relative change", change, "at coordinate", axis)

    zero = [0, 0, 0]
    noise = 2**-56
    args = [zero, diagonal([1]*3), zero, zero, zero, zero,
            diagonal([1]*15), diagonal([noise]*3)]
    _, _, lower, upper = observe(args, 1)
    exact = Fraction(1, 2**56 + 1)
    i = 18 + 15*3 + 3
    if not lower[i] <= exact <= upper[i]:
        raise AssertionError("Incorrect north variance interval")
    midpoint = [(a + b)/2 for a, b in zip(lower[18:], upper[18:], strict=True)]
    print("North variance", exact, "bounds", lower[i], upper[i], "midpoint", midpoint[i-18])
    status, verdict, _, _, low, high = compute(args[:6] + [midpoint, args[7]])
    if midpoint[i-18] <= 0 and (status, verdict, low, high) != (2, 0, [], []):
        raise AssertionError("Reused an invalid covariance")
    print("Next call with midpoint prior returned status", status)

    bound, excess = covariance_bound(args, lower, upper)
    observe(args[:6] + [bound, args[7]], 1)
    print("Row bound accepted, north variance", bound[i-18],
          "maximum relative increase", float(excess))

    gain = Fraction(float(1 / (1 + Fraction(noise))))
    joseph = (1 - gain)**2 + gain**2 * Fraction(noise)
    if joseph != noise or joseph < exact:
        raise AssertionError("Incorrect bound for the rounded gain")
    tight = diagonal([1]*3 + [float(joseph)]*3 + [1]*9)
    observe(args[:6] + [tight, args[7]], 1)
    print("Joseph bound accepted, north variance", float(joseph),
          "relative increase", float(joseph/exact-1))


def metadata():
    clock = turn_recording()
    clock["predictions"][1]["measuredUs"] -= 199999
    for packet in clock["packets"]:
        if packet["receiver"] == "B":
            packet["receivedUs"] -= 199999
    reflection = turn_recording()
    reflection["predictions"][0]["R"][8] = -1
    duplicate = turn_recording()
    packet = next(p for p in duplicate["packets"]
                  if p["receiver"] == "A" and p["ubx"][6:8] == "07")
    duplicate["packets"].append(dict(packet, receivedUs=2000000))
    for name, log in [("clock", clock), ("reflection", reflection), ("late copy", duplicate)]:
        print(name, *(epoch["reason"] for epoch in replay(log)["epochs"]))


if __name__ == "__main__":
    wing()
    rounding()
    metadata()
