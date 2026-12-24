"""Compare propagated covariance with the continuous variational equations of the roll."""
import math

from motion import columns
from reference import cross, matrix, mul, mv, transpose
from roll import DURATION, PERIOD, recording
from trial import replay, scaled
from wing import G, roll


def rx(angle):
    c, s = math.cos(angle), math.sin(angle)
    return [[1, 0, 0], [0, c, -s], [0, s, c]]


def moments(end, intervals):
    """Integrate R(s) (end-s)^n/n! by composite Simpson quadrature."""
    if intervals <= 0 or intervals % 2:
        raise ValueError("Expected a positive, even number of intervals")
    h = end/intervals
    rows = []
    for i in range(intervals+1):
        t = i*h
        w = h/3 * (1 if i in (0, intervals) else 4 if i%2 else 2)
        a = roll(t)
        rows.append((end-t, w*math.cos(a), w*math.sin(a)))
    for n in range(3):
        c = math.fsum(r**n*x for r, x, _ in rows)/math.factorial(n)
        s = math.fsum(r**n*x for r, _, x in rows)/math.factorial(n)
        yield [[end**(n+1)/math.factorial(n+1), 0, 0], [0, c, -s], [0, s, c]]


def transition(end, intervals):
    m0, m1, m2 = moments(end, intervals)
    gravity = [0, 0, G]

    def column(e):
        p, v, a, bg, ba = (e[k:k+3] for k in range(0, 15, 3))
        h0 = mv(rx(roll(0)), a)
        dv = cross(gravity, h0)
        t0, t1, t2 = (mv(m, bg) for m in (m0, m1, m2))
        a0, a1 = mv(m0, ba), mv(m1, ba)
        c1, c2 = cross(gravity, t1), cross(gravity, t2)
        position = [p[i]+end*v[i]+end**2/2*dv[i]-c2[i]-a1[i] for i in range(3)]
        velocity = [v[i]+end*dv[i]-c1[i]-a0[i] for i in range(3)]
        angle = mv(rx(-roll(end)), [h0[i]-t0[i] for i in range(3)])
        return position + velocity + angle + bg + ba

    return columns(column, 15)


def solution(prior, intervals):
    t = transition(DURATION/1e6, intervals)
    return mul(mul(t, matrix(prior, 15)), transpose(t))


def gaps(p, ref):
    delta = scaled(p, ref)
    peak = max(abs(v) for row in delta for v in row)
    return peak, min((delta[i][i], i) for i in range(15))


def check():
    prior = recording()["initial"]["prior"]
    ref = solution(prior, 4096)
    change = gaps(solution(prior, 2048), ref)[0]
    if not change < 1e-12:
        raise AssertionError(("quadrature refinement", change))
    print("Scaled covariance change on quadrature refinement", change)
    last = None
    for hz in [200, 400, 800]:
        log = recording(step_us=1_000_000//hz)
        log["gnss"]["firstUs"] = DURATION + PERIOD
        log["packets"] = []
        result = replay(log, "--series")
        if result["stop"] or result["epochs"] or result["trace"][-1]["measuredUs"] != DURATION:
            raise AssertionError("Expected an uninterrupted inertial run")
        p = matrix(result["trace"][-1]["prior"], 15)
        peak, (lowest, index) = gaps(p, ref)
        print(hz, "Hz, peak scaled gap", peak, "least relative diagonal gap", lowest,
              "at index", index)
        if not peak < 1e-4 or (last is not None and not 3.9 < last/peak < 4.1):
            raise AssertionError((hz, peak, last))
        last = peak


if __name__ == "__main__":
    check()
