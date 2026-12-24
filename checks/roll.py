"""Generate a four-second synthetic roll, with one IMU and one wing antenna."""
import argparse
import json
import math

from fixture import packets_at
from run import turn
from wing import SPEED, inertial, roll, station

WEEK_MS = 604800000
DURATION = 4_000_000
STEP = 5000
FIRST = 2_000_000
PERIOD = 200_000
ORIGIN = WEEK_MS - 2100


def initial_state():
    phi = roll(0)
    return [0, 0, 0, SPEED, 0, 0, math.cos(phi/2), math.sin(phi/2), 0, 0, *([0]*6)]


def recording(*, flex_speed=0, wing=4, step_us=STEP):
    source = {"receiver": "A", "boot": 1}
    samples, packets = [], []
    for us in range(0, DURATION+1, step_us):
        rate, force = inertial(us / 1e6)
        samples.append(dict(measuredUs=us, receivedUs=us+800, data=rate+force))
    for us in range(FIRST, DURATION+1, PERIOD):
        _, velocity = station(us / 1e6, wing, flex_speed)
        mm = [round(1000*v) for v in velocity]
        week, tow = divmod(ORIGIN + us//1000, WEEK_MS)
        packets.extend(packets_at(dict(source, week=2450+week), tow, us, mm,
                                  220000 if us == FIRST else 15000, 20000))
    return dict(format="synthetic-roll-v1", origin=dict(week=2450, towMs=ORIGIN),
                gnss=dict(source, arm=[0, wing, 0], firstUs=FIRST, periodUs=PERIOD),
                stepUs=step_us, durationUs=DURATION, recordedThroughUs=DURATION+250000,
                initial=dict(state=initial_state(), prior=turn()[6]), threshold=16.266,
                limit=1e-10, samples=samples, packets=sorted(packets, key=lambda p: p["receivedUs"]))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--flex-speed", type=float, choices=[0, .25], default=0,
                     help="Peak body-down velocity of the antenna in m/s")
    cli.add_argument("--wing", type=int, choices=[-4, -1, 1, 4], default=4,
                     help="Nominal body-right offset in meters")
    args = cli.parse_args()
    print(json.dumps(recording(flex_speed=args.flex_speed, wing=args.wing), allow_nan=False))
