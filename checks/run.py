"""Compare the same binary64 inputs in Lean, WebAssembly and the compiled C program."""
import argparse
import json
import math
import os
import shlex
import struct
import sys
import subprocess
from fractions import Fraction
from pathlib import Path

from reference import matrix, mul, reference, transpose


def bits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def value(s):
    return struct.unpack("<d", struct.pack("<Q", int(s)))[0]


def diagonal(entries):
    return [v if i == j else 0 for i, v in enumerate(entries) for j in range(len(entries))]


def dense(n):
    a = [[0.03 * (1 + (2*i + j) % 5) if j < i else float(i == j)
          for j in range(n)] for i in range(n)]
    return [x for row in mul(a, transpose(a)) for x in row]


def turn():
    rate = math.pi / 2
    p = diagonal([x*x for x in [1.5, .15, .04, .004, .04] for _ in range(3)])
    noise = diagonal([.08**2, .08**2, .12**2])
    return [[0, 0, 0], diagonal([1, 1, 1]), [0, 0, rate], [0, 0, 0], [.6, .08, -.15],
            [-.08*rate, .6*rate, 0], p, noise]


def recorded_turn(log):
    nn, ne, nd, ee, ed, dd = struct.unpack("<6f", struct.pack(
        "<6f", .0064, .0005, -.0002, .0064, .0001, .0144))
    noise = [nn, ne, nd, ne, ee, ed, nd, ed, dd]
    velocity = {"A": [-126, 942, 0], "B": [172, -935, 0]}
    for p in log["predictions"]:
        receiver = p["receiver"]
        mm = velocity[receiver]
        args = [p[k] for k in ("v", "R", "g", "b")] + [
            log["mounts"][receiver], [v/1000 for v in mm], p["prior"], noise]
        yield receiver, mm, args, p["threshold"]


def cases():
    a = turn()
    yield "stationary turn", a, 16.266, (0, 1)
    yield "offset omitted", a[:4] + [[0, 0, 0]] + a[5:], 16.266, (0, 2)
    example = json.loads(Path("examples/turn.json").read_text())
    for receiver, _, args, threshold in recorded_turn(example):
        yield f"recorded turn {receiver}", args, threshold, (0, 1)

    b = [[2, -1, 3], [0, 0, 1, 1, 0, 0, 0, 1, 0], [.26, -.3, .1], [.01, 0, -.05],
         [-.6, .08, -.15], [2.1, -1.18, 3.04], dense(15), dense(3)]
    yield "dense prior and noise", b, 16.266, (0, 1)
    rotation = [x/63 for x in [53, -26, 22, 2, 43, 46, -34, -38, 37]]
    yield "tilted body", [b[0], rotation, *b[2:]], 16.266, (0, 1)
    yield "correlated zero offset", b[:4] + [[0]*3] + b[5:], 16.266, (0, 1)

    c = a[:4] + [[0]*3, [1, 0, 0], diagonal([.5]*15), diagonal([.5]*3)]
    yield "threshold equality", c, 1.0, (0, 0)
    yield "just inside", c, 1.0 + 1e-12, (0, 1)
    yield "just outside", c, 1.0 - 1e-12, (0, 2)

    p = a[6].copy()
    p[1] = p[15] = 2.4
    yield "indefinite position block", a[:6] + [p, a[7]], 16.266, (2, 0)
    yield "singular prior", a[:6] + [[0] + a[6][1:], a[7]], 16.266, (2, 0)
    n = a[7].copy()
    n[1] = n[3] = .007
    yield "indefinite noise", a[:7] + [n], 16.266, (3, 0)
    yield "asymmetric noise", a[:7] + [[.01, .001, 0, 0, .01, 0, 0, 0, .01]], 16.266, (3, 0)
    yield "truncated rotation", [a[0], a[1][:-1]] + a[2:], 16.266, (1, 0)
    yield "missing covariance entry", a[:7] + [a[7][:-1]], 16.266, (3, 0)
    yield "invalid observation", a[:5] + [[math.nan, 0, 0]] + a[6:], 16.266, (1, 0)
    yield "infinite prior", a[:6] + [[math.inf] + a[6][1:], a[7]], 16.266, (2, 0)
    yield "invalid threshold", a, -1, (1, 0)
    yield "infinite threshold", a, math.inf, (1, 0)
    yield "NaN threshold", a, math.nan, (1, 0)
    yield "arithmetic overflow", a[:2] + [[0, 0, 1e308], a[3], [2, 0, 0]] + a[5:], 16.266, (4, 0)
    limit = [sys.float_info.max, *a[6][1:]]
    yield "posterior interval overflow", a[:6] + [limit, a[7]], 16.266, (5, 0)


def encode(inputs, threshold):
    return [",".join(map(bits, a)) for a in inputs] + [bits(threshold)]


def run(command, data=None):
    result = subprocess.run(command, input=data, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited with {result.returncode}\n{result.stdout}")
    return result.stdout.splitlines()


def parse(lines):
    if len(lines) != 6:
        raise ValueError(f"Expected six result fields, got {lines!r}")
    return tuple(map(int, lines[:4])) + tuple(json.loads(s) for s in lines[4:])


def check_bounds(lower, upper, exact, scale_squared=None):
    a, b = Fraction(value(lower)), Fraction(value(upper))
    if not a <= exact <= b:
        raise AssertionError(f"{float(exact)} outside [{float(a)}, {float(b)}]")
    if scale_squared is None:
        scale_squared = (1 + abs(exact))**2
    if (b - a)**2 * 10**26 > scale_squared:
        raise AssertionError(f"Wide interval [{float(a)}, {float(b)}]")


def verify(args, threshold, result, expected):
    status, verdict, lo, hi, lower, upper = result
    if (status, verdict) != expected:
        raise AssertionError(f"Expected {expected}, got {(status, verdict)}")
    if verdict != 1 and (lower or upper):
        raise AssertionError("Withheld result contained estimates")
    if status:
        return
    distance, estimates = reference(args)
    check_bounds(lo, hi, distance)
    comparison = 1 if value(hi) <= threshold else 2 if value(lo) > threshold else 0
    if verdict != comparison:
        raise AssertionError("Gate disagrees with the returned distance bounds")
    if verdict == 1:
        for i, (a, b, x) in enumerate(zip(lower, upper, estimates, strict=True)):
            try:
                scale = None
                if i >= 18:
                    row, col = divmod(i - 18, 15)
                    scale = Fraction(args[6][16*row]) * Fraction(args[6][16*col])
                check_bounds(a, b, x, scale)
            except AssertionError as err:
                raise AssertionError(f"Output {i}: {err}") from err
        for endpoint in [lower, upper]:
            p = matrix(endpoint[18:], 15)
            if p != transpose(p):
                raise AssertionError("Asymmetric covariance bounds")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wasm", default="dist/velocity.wasm")
    parser.add_argument("--source", action="store_true")
    parser.add_argument("--native")
    options = parser.parse_args()
    tests = list(cases())
    encoded = [encode(args, t) for _, args, t, _ in tests]
    data = "".join("|".join(fields) + "\n" for fields in encoded)
    wasm = run(["node", "checks/wasm.mjs", options.wasm], data)
    if len(wasm) != len(tests) * 6:
        raise ValueError("Wrong number of WebAssembly results")
    if options.source:
        lake = shlex.split(os.environ.get("LAKE", "lake"))
        lean = run([*lake, "env", "lean", "--run", "checks/Source.lean"], data)
        if len(lean) != len(wasm):
            raise ValueError("Wrong number of Lean results")
    for i, (name, args, threshold, expected) in enumerate(tests):
        row = slice(i*6, (i+1)*6)
        result = parse(wasm[row])
        if options.source and result != parse(lean[row]):
            raise AssertionError(f"{name}: WebAssembly and Lean disagree")
        if options.native:
            fields = encoded[i]
            command = [options.native, "call", "velocity", "list:i64,i64,f64,f64,array-u64,array-u64"]
            command.extend("array-u64:" + a for a in fields[:-1])
            if result != parse(run(command + ["f64:" + fields[-1]])):
                raise AssertionError(f"{name}: WebAssembly and C disagree")
        try:
            verify(args, threshold, result, expected)
        except (AssertionError, ValueError) as err:
            raise AssertionError(f"{name}: {err}") from err
        print(f"{name}  status {result[0]}  verdict {result[1]}")


if __name__ == "__main__":
    main()
