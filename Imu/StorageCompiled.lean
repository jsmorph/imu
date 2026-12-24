module

public import Imu.Storage
public import Demos.Gate.GateFlat
public import Verified.Reflect.Command

@[expose] public section
namespace Imu.Storage

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (pages := 1) (cap := 1) (exports := [correction, covariance, transport]) compiled := [
  absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, fmin, fmax,
  make, point, join, add, sub, extreme, mulEnd, mul, divEnd, divCore, div,
  Library.Numerics.Interval.abs, Observation.points,
  Demos.Gate.allFinite, Demos.Gate.symmetric, sizedFinite,
  Positive.trailingUpdate, Positive.pivotStep, positive,
  fail, all, within, parameters, center, endpoints, spread, correction,
  entry, diagonal, relative, stored, retain, covariance, dotRows, transform, transport]

#print axioms compiled.correction.trapFree
#print axioms compiled.covariance.trapFree
#print axioms compiled.transport.trapFree
end Imu.Storage
