"""Analytic motion in a flat, nonrotating frame, with time in seconds."""
from math import cos, pi, sin

G = 9.80665
SPEED = 50.0


def roll(t):
    return pi/12 * sin(t - 2)


def rate(t):
    return pi/12 * cos(t - 2)


def inertial(t):
    angle = roll(t)
    return [rate(t), 0, 0], [0, -G*sin(angle), -G*cos(angle)]


def station(t, y, flex_speed):
    """Return phase center position and velocity for z = (flex_speed / 5) sin(5(t−2))."""
    phase = 5*(t - 2)
    z, dz = flex_speed/5 * sin(phase), flex_speed * cos(phase)
    c, s = cos(roll(t)), sin(roll(t))
    east, down = c*y - s*z, s*y + c*z
    return ([SPEED*t, east, down],
            [SPEED, -rate(t)*down - s*dz, rate(t)*east + c*dz])


def check():
    worst = 0.0
    h = 1e-5
    for y in (-4, -1, 1, 4):
        for flex_speed in (0, 0.25):
            for k in range(801):
                t = k / 200
                _, velocity = station(t, y, flex_speed)
                left, _ = station(t - h, y, flex_speed)
                right, _ = station(t + h, y, flex_speed)
                for a, b, v in zip(left, right, velocity, strict=True):
                    error = abs((b-a)/(2*h) - v)
                    if not error <= 5e-9:
                        raise AssertionError((t, y, flex_speed, a, b, v, error))
                    worst = max(worst, error)
    print("Largest velocity difference from position derivatives (m/s)", worst)


if __name__ == "__main__":
    check()
