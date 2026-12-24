# Stationary turn

[The recording](turn.json) gives two receivers, antenna offsets, timestamped predictions, and synthetic UBX packets.  In the first run the update accounts for antenna motion about a stationary point.  The second run uses the same packets with zero offsets and rejects both fixes.  The [turn calculation](../algorithms.md#stationary-turn) gives the expected distances.

```sh
node replay.mjs examples/turn.json
python3 -B checks/fixture.py --omit-offset | node replay.mjs -
```

The commands run from the project root.  The [wing generator](../checks/roll.py) produces a separate recording with inertial samples.  Its [replay](../README.md#recursive-wing-replay) builds each prediction from the previous estimate.
