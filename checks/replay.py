"""Exercise the public replay command with complete and damaged receiver packets."""
import json
import struct
import subprocess
import unittest
from pathlib import Path

from fixture import frame, turn_recording
from run import bits, verify


def replay(log):
    proc = subprocess.run(["node", "replay.mjs", "-", "--json"], check=True,
                          input=json.dumps(log, allow_nan=False), text=True,
                          stdout=subprocess.PIPE)
    return json.loads(proc.stdout)


def change(packet, offset, fmt, value):
    data = bytes.fromhex(packet["ubx"])
    payload = bytearray(data[6:-2])
    struct.pack_into(fmt, payload, offset, value)
    packet["ubx"] = frame(data[3], payload)


def pvt(log):
    return next(p for p in log["packets"] if p["receiver"] == "A" and p["ubx"][6:8] == "07")


class Replay(unittest.TestCase):
    def test_delayed_turn(self):
        log = turn_recording()
        self.assertEqual(log, json.loads(Path("examples/turn.json").read_text()))
        out = replay(log)
        self.assertEqual(out["discarded"], [])
        self.assertEqual(out["epochs"][0]["delaysUs"], [220000, 20000])
        self.assertEqual(out["epochs"][1]["delaysUs"], [15000, 28000])
        nn, ne, nd, ee, ed, dd = struct.unpack("<6f", struct.pack(
            "<6f", .0064, .0005, -.0002, .0064, .0001, .0144))
        noise = [nn, ne, nd, ne, ee, ed, nd, ed, dd]
        truth = [[-126, 942, 0], [172, -935, 0]]
        for p, obs, mm in zip(log["predictions"], out["epochs"], truth, strict=True):
            self.assertEqual(obs["reason"], "accepted")
            self.assertEqual(obs["mmPerSec"], mm)
            r = obs["result"]
            args = [p[k] for k in ("v", "R", "g", "b")] + [
                log["mounts"][p["receiver"]], [v/1000 for v in mm], p["prior"], noise]
            result = (r["status"], r["verdict"], bits(r["lo"]), bits(r["hi"]),
                      list(map(bits, r["lower"])), list(map(bits, r["upper"])))
            verify(args, p["threshold"], result, (0, 1))

        log["packets"].reverse()
        self.assertEqual(replay(log), out)
        for record in log["predictions"] + log["packets"]:
            record["receiver"] = "A"
        self.assertEqual(replay(log)["epochs"][0], out["epochs"][0])
        omitted = turn_recording(omit_offset=True)
        self.assertEqual(omitted["packets"], turn_recording()["packets"])
        for obs in replay(omitted)["epochs"]:
            self.assertEqual(obs["reason"], "outlier")
            self.assertGreater(obs["result"]["lo"], 31)
            self.assertEqual(obs["result"]["lower"], [])
            self.assertEqual(obs["result"]["upper"], [])

    def test_receiver_mount(self):
        log = turn_recording()
        original = replay(log)["epochs"]
        first = log["predictions"][0]
        other = [p.copy() for p in log["packets"] if p["receiver"] == "B"]
        for packet in other:
            change(packet, 0, "<I", first["towMs"])
        log["packets"].extend(other)
        out = replay(log)
        self.assertEqual(out["epochs"], original)
        self.assertEqual([p["reason"] for p in out["discarded"]], ["wrong-receiver"]*2)

        mounts = log["mounts"]
        first["r"] = mounts["B"]
        for table, reason in [(mounts, "mount-mismatch"), ({"B": mounts["B"]}, "missing-mount"),
                              ({**mounts, "A": [0, 0]}, "invalid-mount")]:
            epochs = replay({**log, "mounts": table})["epochs"]
            self.assertEqual(epochs[0]["reason"], reason)
            self.assertNotIn("result", epochs[0])
            self.assertEqual(epochs[1], original[1])

        log = turn_recording()
        mounts = log.pop("mounts")
        for p in log["predictions"]:
            p["r"] = mounts[p["receiver"]]
        self.assertEqual(replay(log)["epochs"], original)

    def test_rejected_frames(self):
        for key, value, reason in [
            ("week", 2449, "no-prediction"), ("boot", 2, "wrong-boot"),
            ("receiver", "B", "wrong-receiver"), ("ubx", "0xyz", "bad-frame")]:
            with self.subTest(key=key):
                log = turn_recording()
                pvt(log)[key] = value
                out = replay(log)
                self.assertEqual(out["discarded"][0]["reason"], reason)
                self.assertEqual(out["epochs"][0]["reason"], "missing-pvt")
                self.assertNotIn("result", out["epochs"][0])
        for reason, transform in [
            ("bad-length", lambda s: s[:-2]), ("bad-frame", lambda s: s + "00"),
            ("bad-checksum", lambda s: s[:-2] + f"{int(s[-2:], 16) ^ 1:02x}"),
            ("wrong-message", lambda s: s[:6] + "12" + s[8:])]:
            with self.subTest(reason=reason):
                log = turn_recording()
                p = pvt(log)
                p["ubx"] = transform(p["ubx"])
                out = replay(log)
                self.assertEqual(out["discarded"][0]["reason"], reason)
                self.assertNotIn("result", out["epochs"][0])

    def test_clock_and_duplicates(self):
        log = turn_recording()
        packet = pvt(log)
        for delay, outcome in [(250000, "accepted"), (250001, "late"), (-1, "before-measurement")]:
            packet["receivedUs"] = log["predictions"][0]["measuredUs"] + delay
            first = replay(log)["epochs"][0]
            self.assertEqual(first["reason"], outcome)
            self.assertEqual("result" in first, outcome == "accepted")
        log = turn_recording()
        log["predictions"][0]["clockValid"] = False
        self.assertEqual(replay(log)["epochs"][0]["reason"], "invalid-clock")
        log = turn_recording()
        log["packets"].append(pvt(log).copy())
        self.assertEqual(replay(log)["epochs"][0]["reason"], "duplicate-packet")
        log = turn_recording()
        log["predictions"].append({**log["predictions"][0], "receiver": "B"})
        out = replay(log)
        self.assertEqual([e["reason"] for e in out["epochs"]],
                         ["duplicate-prediction", "accepted", "duplicate-prediction"])

    def test_epoch_order(self):
        log = turn_recording()
        first, second = log["predictions"]
        for offset in (0, -1):
            second["measuredUs"] = first["measuredUs"] + offset
            epochs = replay(log)["epochs"]
            self.assertEqual([e["reason"] for e in epochs], ["inconsistent-clock"]*2)
            self.assertTrue(all("result" not in e for e in epochs))

        log = turn_recording()
        for pred in log["predictions"]:
            pred["towMs"] = 604799800 if pred["receiver"] == "A" else 0
            pred["week"] += pred["receiver"] == "B"
            for packet in log["packets"]:
                if packet["receiver"] == pred["receiver"]:
                    packet["week"] = pred["week"]
                    change(packet, 0, "<I", pred["towMs"])
        log["predictions"].reverse()
        epochs = replay(log)["epochs"]
        self.assertEqual([(e["receiver"], e["reason"]) for e in epochs],
                         [("B", "accepted"), ("A", "accepted")])

    def test_receiver_fields(self):
        for packet, offset, fmt, value, reason in [
            ("pvt", 20, "<B", 2, "invalid-fix"), ("pvt", 21, "<B", 0, "invalid-fix"),
            ("pvt", 0, "<I", 360001, "missing-pvt"),
            ("cov", 4, "<B", 1, "invalid-velocity-covariance"),
            ("cov", 6, "<B", 0, "invalid-velocity-covariance"),
            ("cov", 44, "<f", .1, "invalid-noise"), ("cov", 60, "<f", float("nan"), "invalid-noise")]:
            with self.subTest(packet=packet, offset=offset, value=value):
                log = turn_recording()
                change(pvt(log) if packet == "pvt" else log["packets"][0], offset, fmt, value)
                first = replay(log)["epochs"][0]
                self.assertEqual(first["reason"], reason)
                if reason == "invalid-noise":
                    self.assertEqual(first["result"]["lower"], [])
                    self.assertEqual(first["result"]["upper"], [])
                else:
                    self.assertNotIn("result", first)


if __name__ == "__main__":
    unittest.main()
