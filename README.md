# Inertial navigation with LeanExe

This project uses [exaspec](https://exaspec.com) to build a navigation estimator for a rigid body carrying two inertial measurement units (IMUs), two GNSS receivers, and two magnetometers.  The first program updates an existing prediction with one three-axis GNSS velocity observation.  It reports the velocity of a fixed point on the body, allowing the two antennas to occupy different positions.

## A stationary turn

An antenna 0.60 m forward of a stationary pivot moves 0.94 m/s to the right at a clockwise yaw rate of 90°/s.  With the body level and pointing north, a receiver on that antenna should measure about 0.94 m/s east.  Comparing that reading with zero can cause the filter to reject a valid measurement.

The [packet replay](replay.mjs) runs the [WebAssembly program](dist/velocity.wasm) with Node.js.  The [example](examples/turn.json) contains synthetic receiver packets from two antennas.  The first velocity packet arrives 220 ms after measurement, 20 ms past the next prediction epoch.  The replay uses the measurement epoch to find the corresponding prediction.  The tests use Python 3.10 or later for an independent calculation with exact fractions.

```sh
node replay.mjs examples/turn.json
python3 -B checks/run.py
python3 -B checks/replay.py
```

The numerical test before conversion to integer mm/s uses an antenna 0.60 m forward, 0.08 m right, and 0.15 m above the pivot.  The squared Mahalanobis distance uses the inverse innovation covariance to weight the velocity residual.  With the specified offset, the computed interval lies within `[0, 2.90e-29]`.  Assuming a zero offset gives 31.2822, above the test threshold of 16.266.

## Measurement and result

The predicted antenna velocity is `v + R ((g − b) × r)`.  The vector `r` runs from the reference point to the antenna in body coordinates.  The rotation `R` maps body axes (forward, right, down) to navigation axes (north, east, down).  The model treats the bias-corrected gyro rate `g − b` as the rate relative to the navigation frame.  For raw gyros this approximation omits Earth and transport rates.

The [velocity function](Imu/Velocity.lean) checks the inputs and compares the squared distance with the supplied threshold.  Acceptance returns lower and upper bounds on the correction for all 15 error coordinates, the corrected velocity, and the full covariance before the attitude reset.  All other outcomes leave the prediction with the caller and return empty estimate arrays.  The [interface](interface.md) defines the units, array layout, status codes, and time assumptions.

## Proofs and tests

The [geometry proofs](Imu/Geometry.lean) derive antenna velocity from position and establish the signs of the derivatives.  The [correction proof](Imu/CorrectionProof.lean) connects interval arithmetic on binary64 inputs to the exact linearized update and the Joseph covariance formula.  The [posterior proof](Imu/Posterior.lean) establishes that the exact pre-reset covariance is positive definite.  The [compiled program theorem](Imu/Master.lean) identifies the output with the Lean result for a call from a ready store with valid argument representations and space for 57,280 more bytes.  The [file proof](checks/File.lean) checks the distributed WebAssembly bytes against that module.

A source build requires Git, Make, [Elan](https://github.com/leanprover/elan), Node.js, and Python.  Lake uses the pinned revisions in the [dependency manifest](lake-manifest.json).  The first command fetches the mathlib cache.

```sh
lake exe cache get
make test
```

The test audits the axioms used by the project, replays the proofs in fresh Lean processes, rebuilds the WebAssembly file, and compares the result bits with Lean.  The [development notes](devnotes.md) describe the exaspec requests and the optional CompCert tests.  The velocity program matched WebAssembly bit for bit on AArch64 and on an emulated Cortex-M7 for the [test cases](checks/run.py).  The [hardware and measurement plan](hardware.md) covers acquisition, timing, and field tests.  Prediction, attitude reset, sensor selection, and physical measurements remain separate stages.
