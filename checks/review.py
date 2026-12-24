"""Reproduce the numerical and replay examples in the design review."""
import math
from fractions import Fraction

from fixture import turn_recording
from replay import replay
from run import diagonal, encode, parse, run, turn, value, verify


def compute(args):
    data = "|".join(encode(args, 16.266)) + "\n"
    return parse(run(["node", "checks/wasm.mjs", "dist/velocity.wasm"], data))


def observe(args, verdict):
    result = compute(args)
    verify(args, 16.266, result, (0, verdict))
    _, _, lo, hi, lower, upper = result
    return value(lo), value(hi), list(map(value, lower)), list(map(value, upper))


def wing():
    _, rotation, _, bias, _, _, prior, noise = turn()
    rate = math.pi / 12
    velocity = [50, 0, 0]
    print("station_m case measured_down_mps distance_squared corrected_down_mps")
    for y in (-4, 4):
        for name, offset, extra, verdict in [
            ("fixed", y, 0, 1), ("omitted", 0, 0, 2), ("reversed", -y, 0, 2),
            ("moving", y, .25, 1)
        ]:
            down = round(1000 * (rate * y + extra)) / 1000
            args = [velocity, rotation, [rate, 0, 0], bias, [0, offset, 0],
                    [50, 0, down], prior, noise]
            lo, hi, lower, upper = observe(args, verdict)
            corrected = f"{(lower[17] + upper[17]) / 2:.7f}" if lower else "withheld"
            print(y, name, down, f"{(lo + hi) / 2:.8g}", corrected)


def rounding():
    zero = [0, 0, 0]
    args = [zero, diagonal([1]*3), zero, zero, zero, zero,
            diagonal([1]*15), diagonal([2**-56]*3)]
    _, _, lower, upper = observe(args, 1)
    exact = Fraction(1, 2**56 + 1)
    i = 18 + 15*3 + 3
    if not lower[i] <= exact <= upper[i]:
        raise AssertionError("Incorrect north variance interval")
    midpoint = [(a + b)/2 for a, b in zip(lower[18:], upper[18:], strict=True)]
    print("North variance", exact, "bounds", lower[i], upper[i], "midpoint", midpoint[i-18])
    args[6] = midpoint
    status, verdict, _, _, low, high = compute(args)
    if midpoint[i-18] <= 0 and (status, verdict, low, high) != (2, 0, [], []):
        raise AssertionError("Reused an invalid covariance")
    print("Next call with midpoint prior returned status", status)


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
