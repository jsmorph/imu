# Development notes

## 2026-12-24

### Observation time and antenna motion

The first test uses a rotation about a stationary point with an offset antenna.  A second run assumes the antenna sits at the rotation center.  Comparing the two runs isolates the effect of the antenna geometry.  Replaying the same observation at different arrival times checks the host's use of timestamps.

The project pins [LeanExe](https://github.com/exaspec/leanexe/tree/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34) with Lean 4.36.0.  The [navigation example](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/Demos/Navigation/README.md) uses three position observations and a model of orbital motion.  Its [symmetric elimination code](https://github.com/exaspec/leanexe/tree/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/Library/Numerics/LinearAlgebra/Symmetric) also applies to a velocity observation once the new measurement model and covariance satisfy the premises.

- [ ] Specify the observation, the output, and the behavior on failure.
- [ ] Check the Lean definitions, the generated code, and the proofs.
- [ ] Replay a turn and a delayed observation against an independent calculation.
- [x] Document the hardware assumptions and remaining measurements.

### Geometry check

The first exaspec request specified the two coordinate frames, the antenna offset, and the direction of the rotation.  It asked for the signs of the observation derivatives and a clockwise turn about a stationary point.  The [proofs](Imu/Geometry.lean) derive the velocity from the position of a point on a rigid body and exhibit a family of yaw rotations that satisfies the angular-rate assumption.

Write `[w]× x = w × x`.  A small body rotation changes the attitude on the right, so the attitude block is `−R [(ω − b) × r]×`.  The bias block is `R [r]×` because subtracting a change to the bias reverses the order in the cross product.  The derivative theorem applies to any differentiable attitude curve with that tangent.  The separate expansion for `R (I + [δθ]×)` gives the mixed term for this first-order approximation.
