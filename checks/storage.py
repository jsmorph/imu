"""Check stored corrections, covariance bounds, and congruences against exact fractions."""
import argparse
import json
import math
import os
import shlex
from fractions import Fraction as Q

from reference import add, check_posterior, matrix, mul, reference, transpose
from review import observe
from run import dense, diagonal, encode, run, turn, value

LIMIT = 1e-10


def rational(a):
    return matrix(list(map(Q, a)), 15)


def units(p):
    return [math.sqrt(x) for x in p[::16]]


def cases():
    args = turn()
    scales = units(args[6])
    _, _, lo, hi = observe(args, 1)
    _, exact = reference(args)
    yield "correction", lo[:18], hi[:18], scales, LIMIT, 0, exact[:18]
    yield "covariance", lo[18:], hi[18:], scales, LIMIT, 0, matrix(exact[18:], 15)

    z = [0]*3
    unit = diagonal([1]*15)
    ones = [1]*15
    for noise, expected in [(1e-3, 0), (1e-8, 3), (2**-56, 3)]:
        args = [z, diagonal([1]*3), z, z, z, z, unit, diagonal([noise]*3)]
        _, _, lo, hi = observe(args, 1, 1)
        _, exact = reference(args)
        if noise == 1e-8 and lo[66] <= 0:
            raise AssertionError("The positive, wide case lost its positive lower end")
        yield "covariance", lo[18:], hi[18:], ones, LIMIT, expected, matrix(exact[18:], 15)

    p = dense(15)
    t = diagonal([1]*15)
    for i, j, v in [(6, 7, -.12), (7, 6, .15), (7, 8, .03), (4, 13, -.005)]:
        t[15*i+j] = v
    a = rational(t)
    yield "transport", t, p, units(p), LIMIT, 0, mul(mul(a, rational(p)), transpose(a))
    yield "transport", t, p, units(p), 0, 3, None
    yield "transport", [1e308, *t[1:]], p, units(p), LIMIT, 2, None
    yield "transport", t, p[:-1], ones, LIMIT, 1, None
    yield "covariance", unit, unit, ones[:-1] + [0], LIMIT, 1, None
    yield "covariance", unit, unit, ones, math.nan, 1, None
    yield "covariance", unit, unit, ones, 1, 1, None
    bad = [-1, *unit[1:]]
    yield "covariance", bad, bad, ones, LIMIT, 4, None
    yield "covariance", unit, bad, ones, LIMIT, 2, None
    asym = [1, .02, *unit[2:]]
    yield "covariance", unit, asym, ones, LIMIT, 1, None

    small = [0]*18
    for end, expected in [(1e-12, 0), (1e-7, 3), (-1e-9, 2)]:
        yield "correction", small, [0]*17 + [end], scales, LIMIT, expected, small


def verify(case, status, words):
    op, lo, hi, scales, limit, expected, exact = case
    if status != expected:
        raise AssertionError((op, expected, status))
    if status:
        if words:
            raise AssertionError("Failed storage returned data")
        return
    rounded = list(map(Q, map(value, words)))
    if op == "correction":
        lengths = scales + scales[3:6]
        for i, (x, a, b, m, s) in enumerate(zip(exact, lo, hi, rounded, lengths, strict=True)):
            if not Q(a) <= x <= Q(b) or max(abs(m-Q(a)), abs(m-Q(b))) > Q(limit)*Q(s):
                raise AssertionError((i, m, x, s))
        return
    stored = matrix(rounded, 15)
    check_posterior(stored)
    check_posterior(add(stored, exact, -1))
    gap = max((stored[i][i]-exact[i][i])/stored[i][i] for i in range(15))
    if gap > Q(limit):
        raise AssertionError((op, gap))
    print(op, "largest relative excess over the exact diagonal", float(gap))


def check(source):
    tests = list(cases())
    data = "".join("|".join([op, *encode([a, b, s], t)]) + "\n"
                   for op, a, b, s, t, _, _ in tests)
    wasm = run(["node", "checks/storage.mjs"], data)
    if source:
        lake = shlex.split(os.environ.get("LAKE", "lake"))
        lean = run([*lake, "env", "lean", "--run", "checks/Source.lean"], data)
        if wasm != lean:
            raise AssertionError("Lean and WebAssembly storage words differ")
    for case, code, row in zip(tests, wasm[::2], wasm[1::2], strict=True):
        verify(case, int(code), json.loads(row))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", action="store_true")
    check(parser.parse_args().source)
