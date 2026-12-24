"""Compare three-axis updates with an exact calculation on binary64 inputs."""
from fractions import Fraction as Q


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return [b*z - c*y, c*x - a*z, a*y - b*x]


def mv(a, x):
    return [dot(row, x) for row in a]


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def mul(a, b):
    columns = transpose(b)
    return [[dot(row, col) for col in columns] for row in a]


def add(a, b, sign=1):
    return [[x + sign*y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inverse3(s):
    a, b, c = s
    cols = [cross(b, c), cross(c, a), cross(a, b)]
    det = dot(a, cols[0])
    if det == 0:
        raise ValueError("Singular innovation covariance")
    return [[v / det for v in row] for row in transpose(cols)]


def joseph(p, h, noise, k):
    a = add(identity(len(p)), mul(k, h), -1)
    return add(mul(mul(a, p), transpose(a)), mul(mul(k, noise), transpose(k)))


def matrix(data, n):
    if len(data) != n*n:
        raise ValueError(f"Expected a {n} by {n} matrix")
    return [data[k:k+n] for k in range(0, n*n, n)]


def minus(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def check_posterior(cov):
    if cov != transpose(cov):
        raise ArithmeticError("Asymmetric Joseph covariance")
    while cov:
        pivot = cov[0][0]
        if pivot <= 0:
            raise ArithmeticError("Nonpositive pivot in the exact Joseph covariance")
        cov = [[x - row[0]*y/pivot for x, y in zip(row[1:], cov[0][1:], strict=True)]
               for row in cov[1:]]


def observation(args):
    v, rot, gyro, bias, arm, z, prior, noise = ([Q(x) for x in a] for a in args)
    rot = matrix(rot, 3)
    w = cross(minus(gyro, bias), arm)
    residual = minus(minus(z, v), mv(rot, w))
    columns = []
    for direction in identity(15):
        dv, angle, db = direction[3:6], direction[6:9], direction[9:12]
        motion = minus(cross(angle, w), cross(db, arm))
        columns.append([x+y for x, y in zip(dv, mv(rot, motion), strict=True)])
    return v, matrix(prior, 15), transpose(columns), matrix(noise, 3), residual


def reference(args):
    """Return the exact distance, correction, velocity and Joseph covariance."""
    v, p, h, noise, residual = observation(args)
    c = mul(p, transpose(h))
    inv = inverse3(add(mul(h, c), noise))
    k = mul(c, inv)
    q = dot(residual, mv(inv, residual))
    d = mv(k, residual)
    cov = joseph(p, h, noise, k)
    velocity = [x+y for x, y in zip(v, d[3:6], strict=True)]
    check_posterior(cov)
    return q, d + velocity + [x for row in cov for x in row]
