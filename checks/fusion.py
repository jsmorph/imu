"""Compare complete Lean and WebAssembly steps and check preservation at every stage."""
import argparse
import os
import shlex

from run import bits, diagonal, encode, parse, run
from wing import G


def cases():
    x = [0, -0.0, 0, 0, 0, 0, 1, *([0]*9)]
    p = diagonal([1]*15)
    p[1] = p[15] = -0.0
    n = diagonal([1]*3)
    zero = [0]*3

    def observe(*, state=x, prior=p, z=1, noise=n, threshold=16.266, limit=1e-10):
        return "observe", [state, prior, zero, zero, [z, 0, 0], noise], threshold, limit

    yield observe(), (0, 0)
    yield observe(state=x[:-1]), (1, 1)
    yield observe(noise=[0]*9), (2, 3)
    yield observe(z=50), (3, 2)
    yield observe(prior=diagonal([.5]*15), noise=diagonal([.5]*3), threshold=1), (3, 0)
    yield observe(limit=0), (4, 3)
    yield observe(z=0, noise=diagonal([1e-8]*3)), (5, 3)
    correlated = p.copy()
    correlated[3*15+6] = correlated[6*15+3] = .75
    yield observe(prior=correlated, z=4), (6, 2)
    wide = correlated.copy()
    wide[8*15+8] = 1e12
    yield observe(prior=wide), (7, 3)
    sample = [0, 0, 0, 0, 0, -G]
    for dt, limit, expected in [(.005, 1e-10, (0, 0)), (0, 1e-10, (8, 1)), (.005, 0, (9, 3))]:
        yield ("propagate", [x, p, sample, sample], dt, limit), expected
    yield ("propagate", [x, p[:-1], sample, sample], .005, 1e-10), (1, 2)


def check(source):
    tests = list(cases())
    data = "".join("|".join([op, *encode(args, t), bits(lim)]) + "\n"
                   for (op, args, t, lim), _ in tests)
    wasm = run(["node", "checks/fusion.mjs"], data)
    if len(wasm) != 6*len(tests):
        raise ValueError("Wrong number of fusion results")
    if source:
        lake = shlex.split(os.environ.get("LAKE", "lake"))
        lean = run([*lake, "env", "lean", "--run", "checks/Source.lean"], data)
        if wasm != lean:
            raise AssertionError("Lean and WebAssembly fusion words differ")
    for i, ((op, inputs, _, _), expected) in enumerate(tests):
        stage, code, _, _, state, prior = parse(wasm[6*i:6*i+6])
        if (stage, code) != expected:
            raise AssertionError((op, expected, stage, code))
        if stage and [state, prior] != [[int(bits(v)) for v in a] for a in inputs[:2]]:
            raise AssertionError(f"{op} failure at stage {stage} changed the input estimate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", action="store_true")
    check(parser.parse_args().source)
