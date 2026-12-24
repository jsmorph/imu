module

public import Imu.Velocity
public import Imu.Predict
public import Imu.Storage

@[expose] public section
namespace Imu.Fusion

structure Change where
  stage : UInt64
  reason : UInt64
  lo : Float
  hi : Float
  state : Array Float
  prior : Array Float

def ready (x p : Array Float) : Bool := Motion.stateOK x && positive p 15

def copy (a : Array Float) : Array Float :=
  LeanExe.build a.size.toUInt64 fun i => a[i.toNat]!

def keep (x p : Array Float) (stage reason : UInt64) (lo hi : Float) : Change :=
  ⟨stage, reason, lo, hi, copy x, copy p⟩

def part (a : Array Float) (start n : UInt64) : Array Float :=
  LeanExe.build n fun i => a[(start+i).toNat]!

def scales (p : Array Float) : Array Float :=
  LeanExe.build 15 fun i => p[(16*i).toNat]!.sqrt

def propagate (x p first last : Array Float) (dt limit : Float) : Change :=
  if sizedFinite p 225 then
    let y := Motion.predict x first last dt
    if y.1 == 0 then
      let b := Storage.transport y.2.2 p (scales p) limit
      if b.1 == 0 then ⟨0, 0, 0.0, 0.0, y.2.1, b.2⟩
      else keep x p 9 b.1 0.0 0.0
    else keep x p 8 y.1 0.0 0.0
  else keep x p 1 2 0.0 0.0

def replace (x p s c b : Array Float) (lo hi limit : Float) : Change :=
  let y := Motion.inject x c
  if y.1 == 0 then
    let r := Storage.transport y.2.2 b s limit
    if r.1 == 0 then ⟨0, 0, lo, hi, y.2.1, r.2⟩
    else keep x p 7 r.1 lo hi
  else keep x p 6 y.1 lo hi

def applyEstimate (x p : Array Float) (a : Result) (limit : Float) : Change :=
  let s := scales p
  let c := Storage.correction (part a.lower 0 18) (part a.upper 0 18) s limit
  if c.1 == 0 then
    let b := Storage.covariance (part a.lower 18 225) (part a.upper 18 225) s limit
    if b.1 == 0 then replace x p s c.2 b.2 a.lo a.hi limit
    else keep x p 5 b.1 a.lo a.hi
  else keep x p 4 c.1 a.lo a.hi

def observe (x p gyro arm z noise : Array Float) (threshold limit : Float) : Change :=
  if Motion.stateOK x then
    let a := velocity (part x 3 3) (Motion.rotation x) gyro (part x 10 3) arm z p noise threshold
    if a.status == 0 then
      if a.verdict == 1 then applyEstimate x p a limit
      else keep x p 3 a.verdict a.lo a.hi
    else keep x p 2 a.status 0.0 0.0
  else keep x p 1 1 0.0 0.0

end Imu.Fusion
