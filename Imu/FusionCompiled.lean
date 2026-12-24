module

public import Imu.Fusion
public import Imu.Compiled
public import Imu.MotionCompiled

@[expose] public section
namespace Imu.Fusion

instance : LeanExe.Pipeline.Flat Change
    (UInt64 × UInt64 × Float × Float × Array Float × Array Float) :=
  ⟨fun c => (c.stage, c.reason, c.lo, c.hi, c.state, c.prior)⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval
  Library.Numerics.LinearAlgebra.Symmetric Observation in
verified_compile (pages := 2) (cap := 2) (exports := [ready, propagate, observe]) compiled := [
  absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, fmin, fmax,
  make, point, join, add, sub, neg, extreme, mulEnd, mul, divEnd, divCore, div,
  Library.Numerics.Interval.abs, Library.Numerics.Interval.sq, clamp, elimStep, reduceBlock,
  points, spin, Observation.residual, rotateSkew, jacobian, crossCov, innovationCov, Update.solve,
  withhold, extract, complete, release, finish, correct,
  Demos.Gate.allFinite, Demos.Gate.symmetric, sizedFinite, validObservation,
  Positive.trailingUpdate, Positive.pivotStep, positive, velocity,
  Motion.unit, Motion.stateOK, Motion.coefficients, Motion.normalize, Motion.advance, Motion.matrix,
  Motion.rotation, Motion.rotationRow, Motion.move, Motion.crossEntry, Motion.differential,
  Motion.transition, Motion.resetMatrix, Motion.midpoint, Motion.failed, Motion.candidate,
  Motion.predict, Motion.inject, Storage.fail, Storage.all, Storage.within, Storage.parameters,
  Storage.center, Storage.endpoints, Storage.spread, Storage.correction, Storage.entry,
  Storage.diagonal, Storage.relative, Storage.stored, Storage.retain, Storage.covariance,
  Storage.dotRows, Storage.transform, Storage.transport,
  ready, Fusion.copy, keep, part, scales, propagate, Fusion.replace, applyEstimate, observe]

#print axioms compiled.ready.trapFree
#print axioms compiled.propagate.trapFree
#print axioms compiled.observe.trapFree
end Imu.Fusion
