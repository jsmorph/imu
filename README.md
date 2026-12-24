# Inertial navigation with LeanExe

This project uses [exaspec](https://exaspec.com) to develop a navigation estimator for a rigid body carrying two inertial measurement units (IMUs), two GNSS antennas and receivers, and two magnetometers.  The first calculation corrects a GNSS velocity measurement for the motion of the antenna during a turn.  The planned system reports the motion of a fixed point on the body, even when it changes receivers.

## A stationary turn

An antenna 0.60 m forward of a stationary pivot moves 0.94 m/s to the right at a clockwise yaw rate of 90°/s.  With the body level and pointing north, a receiver on that antenna should measure about 0.94 m/s east.  A filter that compares this reading with zero can reject a valid measurement.

The predicted antenna velocity is `v + R ((ω − b) × r)`.  The vector `r` runs from the reference point to the antenna in body coordinates, and `ω − b` is the measured angular velocity minus the gyro bias.  The rotation `R` maps body coordinates (forward, right, down) to local navigation coordinates (north, east, down).  The host must supply a state and angular rate at the time of the observation.

## Geometry proofs

The [velocity model](Imu/Geometry.lean) derives the velocity of the antenna by differentiating its position.  The theorem `hasDerivAt_predict` gives the response to small changes in velocity, attitude, and gyro bias.  The theorem `innovation_turn` gives the residual in the stationary turn with and without the antenna offset.

With Git, Make, and [Elan](https://github.com/leanprover/elan) available, the following commands fetch the pinned dependencies and check the proofs.

```sh
lake exe cache get
make test
```

The test builds the Lean modules, checks the axioms that their declarations use, and replays the proofs in fresh Lean processes.  The geometry theorems concern real numbers.  Their physical interpretation assumes a rigid mounting, an attitude in the stated frames, and correctly timed observations.

## Development

The first milestone covers the three-axis velocity update, its proofs, and replay of timestamped measurements.  LeanExe compiles the estimator code.  The host handles sensor data and calls the compiled functions.  The [development notes](devnotes.md) record the tests and their limits.  The [hardware and measurement plan](hardware.md) covers acquisition, clocks, memory, and field tests.
