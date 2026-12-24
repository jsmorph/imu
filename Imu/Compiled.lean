module

public import Imu.Velocity
public import Demos.Gate.GateFlat
public import Verified.Reflect.Command

@[expose] public section
namespace Imu

instance : LeanExe.Pipeline.Flat Result
    (UInt64 × UInt64 × Float × Float × Array Float × Array Float) :=
  ⟨fun r => (r.status, r.verdict, r.lo, r.hi, r.lower, r.upper)⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval
  Library.Numerics.LinearAlgebra.Symmetric Observation in
verified_compile (pages := 1) (cap := 1) (exports := [velocity]) compiled := [
  absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, fmin, fmax,
  point, join, add, sub, neg, extreme, mulEnd, mul, divEnd, divCore, div,
  Library.Numerics.Interval.abs, Library.Numerics.Interval.sq, clamp, elimStep, reduceBlock,
  points, spin, Observation.residual, rotateSkew, jacobian, crossCov, innovationCov, Update.solve,
  withhold, extract, complete, release, finish, correct,
  Demos.Gate.allFinite, Demos.Gate.symmetric, sizedFinite, validObservation,
  Positive.trailingUpdate, Positive.pivotStep, positive, velocity]

#print axioms compiled.velocity.trapFree
end Imu
