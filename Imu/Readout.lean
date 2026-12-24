module

public import Imu.Observation

@[expose] public section

namespace Imu
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric

structure Result where
  status : UInt64
  verdict : UInt64
  lo : Float
  hi : Float
  lower : Array Float
  upper : Array Float
  deriving Inhabited

def withhold (status verdict : UInt64) (lo hi : Float) : Result :=
  ⟨status, verdict, lo, hi, LeanExe.build 0 fun _ => 0.0, LeanExe.build 0 fun _ => 0.0⟩

/-- Error estimates, corrected velocity, then the full pre-reset covariance.
Read the lower triangle for both copies of each off-diagonal entry. -/
def extract (v : Array Float) (e : Elim) : Array Interval :=
  LeanExe.build 243 fun t =>
    if t < 15 then e.r[(t + 3).toNat]!
    else if t < 18 then add (point v[(t - 15).toNat]!) e.r[(t - 9).toNat]!
    else
      let i := (t - 18) / 15 + 3
      let j := (t - 18) % 15 + 3
      if i < j then e.a[(j * 18 + i).toNat]! else e.a[(i * 18 + j).toNat]!

def complete (a : Array Interval) : Bool :=
  LeanExe.loop 243 true fun i ok => ok && a[i.toNat]!.status == 0

def release (v : Array Float) (e : Elim) (lo hi : Float) : Result :=
  let a := extract v e
  if complete a then
    ⟨0, 1, lo, hi, LeanExe.build 243 fun i => a[i.toNat]!.lo,
      LeanExe.build 243 fun i => a[i.toNat]!.hi⟩
  else withhold 5 0 0.0 0.0

def finish (v : Array Float) (e : Elim) (threshold : Float) : Result :=
  if e.status == 0 then
    let q := clamp e.acc 0.0 e.acc.hi
    if q.status == 0 then
      if q.hi ≤ threshold then release v e q.lo q.hi
      else if threshold < q.lo then withhold 0 2 q.lo q.hi
      else withhold 0 0 q.lo q.hi
    else withhold 4 0 0.0 0.0
  else withhold 4 0 0.0 0.0

end Imu
