# Inertial navigation with LeanExe

This project simulates a [Cessna 172 recorder](system.md) and replays its measurements on a computer.  An error-state extended Kalman filter predicts motion from an inertial measurement unit and corrects it with satellite velocity measurements.  The current trial uses one inertial unit and one GNSS receiver from the [proposed instrument set](hardware.md).  The [3D model](model/README.md) shows the uninstalled instruments.  The [system diagram](model/system.svg) traces the signals through desktop replay.

[![Bench model with dual GNSS, inertial, and magnetic instruments](model/assembly.png)](model/README.md)

## Recursive wing replay

```sh
python3 -B checks/roll.py | node roll.mjs -
python3 -B checks/roll.py --flex-speed 0.25 | node roll.mjs -
```

Both runs prescribe the same roll at constant altitude.  In the second run, a downward antenna speed of 0.25 m/s relative to its nominal position on the airframe produced a downward fuselage estimate of 0.166 m/s at the first fix.  The true downward velocity was zero.  The [simulation results](simulation.md#recursive-results) cover four mounting positions.  The [output options](interface.md#synthetic-roll-recording) include a 100 Hz time series.

## Stationary turn

```sh
node replay.mjs examples/turn.json
```

The [example](examples/README.md) uses recorded predictions and delayed packets.  Both antennas move as the body turns about a stationary point.  Accounting for that motion changes both decisions from rejection to acceptance.

## Measurement algorithm

The filter corrects 15 error coordinates and resets the attitude error after each accepted observation.  Interval arithmetic bounds the distance used by the gate and the stored covariance for each numerical transform.  The [algorithms](algorithms.md#measurement-algorithm) and [interface](interface.md) explain the calculations and failure conditions.

## Verification

We used [exaspec](https://exaspec.com) to develop [Lean proofs](Imu/README.md) and LeanExe to compile the [WebAssembly programs](dist/README.md).  A failed step returns the incoming state and covariance unchanged.  The [host](host/README.md) and [independent tests](checks/README.md) exercise the compiled files.  The [proof index](algorithms.md#verification) and [review](review.md) distinguish numerical guarantees from physical assumptions.
