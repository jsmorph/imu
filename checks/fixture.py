"""Make the synthetic replay file from two body orientations and full UBX frames."""
import argparse
import json
import math
import struct

from run import turn


def frame(message, payload):
    body = struct.pack("<BBH", 1, message, len(payload)) + payload
    a = b = 0
    for x in body:
        a = (a + x) % 256
        b = (b + a) % 256
    return (b"\xb5\x62" + body + bytes([a, b])).hex()


def packets_at(source, tow, epoch, velocity, pvt_us, cov_us, *, noise=None):
    if noise is None:
        noise = (.0064, .0005, -.0002, .0064, .0001, .0144)
    pvt, cov = bytearray(92), bytearray(64)
    struct.pack_into("<I", pvt, 0, tow)
    struct.pack_into("<BB", pvt, 20, 3, 1)
    struct.pack_into("<iii", pvt, 48, *velocity)
    struct.pack_into("<I", cov, 0, tow)
    cov[6] = 1
    struct.pack_into("<6f", cov, 40, *noise)
    return [dict(source, receivedUs=epoch + pvt_us, ubx=frame(7, pvt)),
            dict(source, receivedUs=epoch + cov_us, ubx=frame(0x36, cov))]


def turn_recording(*, omit_offset=False):
    v, _, g, b, arm, _, prior, _ = turn()
    mounts, predictions, packets = {}, [], []
    for i, name in enumerate(["A", "B"]):
        tow = 360000 + 200*i
        epoch = 1000000 + 200000*i
        source = {"receiver": name, "boot": 1, "week": 2450}
        angle = i * math.pi/10
        c, s = math.cos(angle), math.sin(angle)
        r = [arm[0] * (-1)**i, arm[1], arm[2]]
        mounts[name] = [0, 0, 0] if omit_offset else r
        rotation = [c, -s, 0, s, c, 0, 0, 0, 1]
        predictions.append(dict(source, towMs=tow, measuredUs=epoch, clockValid=True,
                                v=v, R=rotation, g=g, b=b,
                                prior=prior, threshold=16.266))
        north = round(-1000*g[2]*(c*r[1] + s*r[0]))
        east = round(1000*g[2]*(c*r[0] - s*r[1]))
        packets.extend(packets_at(source, tow, epoch, [north, east, 0],
                                  [220000, 15000][i], [20000, 28000][i]))
    return {"version": 1, "synthetic": True, "mounts": mounts, "predictions": predictions,
            "packets": sorted(packets, key=lambda p: p["receivedUs"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omit-offset", action="store_true",
                        help="Use zero mounting offsets and keep the same packets")
    args = parser.parse_args()
    print(json.dumps(turn_recording(omit_offset=args.omit_offset), allow_nan=False, indent=2))
