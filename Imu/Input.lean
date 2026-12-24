module

public import Demos.Gate.GateProgram

@[expose] public section

namespace Imu
open Library.Numerics.Bounds

def sizedFinite (a : Array Float) (n : UInt64) : Bool :=
  if a.size.toUInt64 == n then Demos.Gate.allFinite a n else false

def validObservation (v R g b r z : Array Float) (threshold : Float) : Bool :=
  finite threshold && 0.0 ≤ threshold && sizedFinite v 3 && sizedFinite R 9 &&
  sizedFinite g 3 && sizedFinite b 3 && sizedFinite r 3 && sizedFinite z 3

end Imu
