module

public import Imu.Predict
public import Demos.Gate.GateFlat
public import Verified.Reflect.Command

@[expose] public section
namespace Imu.Motion

instance : LeanExe.Pipeline.Flat V3 (Float × Float × Float) :=
  ⟨fun v => (v.x, v.y, v.z)⟩
instance : LeanExe.Pipeline.Flat Quaternion (Float × Float × Float × Float) :=
  ⟨fun q => (q.w, q.x, q.y, q.z)⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds in
verified_compile (pages := 1) (cap := 1) (exports := [rotation, predict, inject]) compiled := [
  absBits, finite, Demos.Gate.allFinite, sizedFinite,
  unit, stateOK, coefficients, normalize, advance, matrix, rotation, rotationRow, move,
  crossEntry, differential, transition, resetMatrix, midpoint, failed, candidate, predict, inject]

#print axioms compiled.rotation.trapFree
#print axioms compiled.predict.trapFree
#print axioms compiled.inject.trapFree
end Imu.Motion
