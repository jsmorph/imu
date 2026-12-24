module

public import Imu.Readout
public import Imu.Solve

@[expose] public section

namespace Imu
open Observation

def correct (v R g b r z prior noise : Array Float) (threshold : Float) : Result :=
  let arm := points r 3
  let w := spin g b arm
  let e := residual z v R w
  let h := jacobian R w arm
  let p := points prior 225
  let c := crossCov p h
  let s := innovationCov h c noise
  finish v (Update.solve s c p e) threshold

end Imu
