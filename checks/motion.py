"""Compare the motion calls with Lean, independent equations, and an analytic roll."""
import argparse
import json
import math
import os
import shlex

from reference import add, cross, dot, identity, mul, mv, transpose
from run import bits, run, value
from wing import G, SPEED, inertial, roll


def quat(a):
    angle = math.hypot(*a)
    k = math.sin(angle / 2) / angle if angle else .5
    return [math.cos(angle / 2), *(k*x for x in a)]


def product(p, q):
    v, w = p[1:], q[1:]
    return [p[0]*q[0] - dot(v, w),
            *(p[0]*b + q[0]*a + c for a, b, c in zip(v, w, cross(v, w), strict=True))]


def columns(op, n):
    return transpose([op(v) for v in identity(n)])


def rotation(q):
    inv = [q[0], *(-x for x in q[1:])]
    return columns(lambda v: product(product(q, [0, *v]), inv)[1:], 3)


def reference_step(x, first, last, dt):
    u, f = ([.5*(first[i] + last[i]) - x[10+i] for i in r]
            for r in (range(3), range(3, 6)))
    q = x[6:10]
    half = product(q, quat([.5*dt*v for v in u]))
    r = rotation(half)
    accel = mv(r, f)
    accel[2] += G
    velocity = [v + dt*a for v, a in zip(x[3:6], accel, strict=True)]
    position = [x[i] + .5*dt*(x[i+3]+velocity[i]) for i in range(3)]
    state = position + velocity + product(q, quat([dt*v for v in u])) + x[10:]

    def derivative(e):
        angle = e[6:9]
        dv = mv(r, [a-b for a, b in zip(cross(angle, f), e[12:], strict=True)])
        rate = [a-b for a, b in zip(cross(angle, u), e[9:12], strict=True)]
        return e[3:6] + dv + rate + [0]*6

    a = columns(lambda e: [dt*z for z in derivative(e)], 15)
    return state, add(add(identity(15), a), [[s/2 for s in row] for row in mul(a, a)])


def reference_reset(x, c):
    d = c[6:9]
    state = [x[i]+c[i] for i in range(3)] + c[15:] + product(x[6:10], quat(d))
    state += [x[i+1]+c[i] for i in range(9, 15)]

    def column(e):
        # The integral of exp(-s [d]×) from 0 to 1.
        y = term = e[6:9]
        for k in range(1, 24):
            term = [v/(k+1) for v in cross(term, d)]
            y = [a+b for a, b in zip(y, term, strict=True)]
        return e[:6] + y + e[9:]

    return state, columns(column, 15)


def flatten(a):
    return [v for row in a for v in row]


def cases():
    x = [1, -2, 3, 47, 5, -4, *quat([.7, -.4, 2]), .01, -.02, .03, .1, .3, -.2]
    bad = x[:6] + [0]*4 + x[10:]
    a = [.4, -.7, .8, -2, 3, -10]
    b = [-.6, .1, -.7, .3, 1, -9]
    yield [x], flatten(rotation(x[6:10]))
    yield [bad], []
    for u in [a, [150, -100, 25, 2, 3, 4]]:
        inputs = [x, u, b, .005]
        yield inputs, (0, *reference_step(*inputs))
    for d in [[0]*3, [1e-11, 0, -1e-10], [.4, -.1, .6], [0, -1, 0]]:
        c = [1, 2, 3, 3, .1, -.2, *d, .01, -.02, .03, 1.1, -.4, .3, 50, 5.1, -4.2]
        yield [x, c], (0, *reference_reset(x, c))
    for t in [0, -.1, math.nan, math.nextafter(.005, 1)]:
        yield [x, a, b, t], (1, [], [])
    for inputs in [[bad, a, b, .005], [x, a[:-1], b, .005], [x, [math.inf]*18], [x, []]]:
        yield inputs, (1, [], [])
    yield [x, [0]*6 + [1, 0, .001] + [0]*9], (2, [], [])
    yield [x, [500]*6, b, .005], (2, [], [])
    yield [[1e308, *x[1:]], [1e308] + [0]*17], (3, [], [])


def compare(words, expected):
    for i, (w, x) in enumerate(zip(words, expected, strict=True)):
        if not math.isclose(value(w), x, rel_tol=3e-15, abs_tol=2e-15):
            raise AssertionError((i, value(w), x))


def check(source):
    tests = list(cases())
    data = "".join("|".join(",".join(map(bits, a)) if isinstance(a, list) else bits(a)
                            for a in args) + "\n" for args, _ in tests)
    wasm = run(["node", "checks/motion.mjs"], data)
    if source:
        command = shlex.split(os.environ.get("LAKE", "lake"))
        lean = run([*command, "env", "lean", "--run", "checks/Source.lean"], data)
        if lean != wasm:
            raise AssertionError("Lean and WebAssembly motion words differ")
    lines = iter(wasm)
    for args, result in tests:
        if len(args) == 1:
            compare(json.loads(next(lines)), result)
            continue
        status, state, transform = result
        if int(next(lines)) != status:
            raise AssertionError((args, status))
        compare(json.loads(next(lines)), state)
        compare(json.loads(next(lines)), flatten(transform))
    if list(lines):
        raise AssertionError("Extra output from motion")


def accuracy(hz):
    initial = [0, 0, 0, SPEED, 0, 0, *quat([roll(0), 0, 0]), *([0]*6)]
    samples = [flatten(inertial(i/hz)) for i in range(4*hz+1)]
    data = json.dumps(dict(initial=initial, dt=1/hz, samples=samples), allow_nan=False)
    poses = run(["node", "checks/motion.mjs", "track"], data)
    worst = [0.0]*3
    for k, row in zip(range(1, 4*hz+1), poses, strict=True):
        t, y = k/hz, json.loads(row)
        errors = [math.dist(y[:3], [SPEED*t, 0, 0]), math.dist(y[3:6], [SPEED, 0, 0]),
                  2*math.dist(y[6:10], quat([roll(t), 0, 0]))]
        worst = list(map(max, worst, errors))
    print(hz, "Hz, maximum position, velocity, and twice quaternion distance", *worst)
    return worst


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", action="store_true")
    check(parser.parse_args().source)
    coarse = accuracy(200)
    for rate in [400, 800]:
        fine = accuracy(rate)
        if not all(3.9 < a/b < 4.1 for a, b in zip(coarse, fine, strict=True)):
            raise AssertionError((rate, coarse, fine))
        coarse = fine
