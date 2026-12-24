module

public import Demos.Gate.GateProgram

@[expose] public section

namespace Imu.Observation
open Library.Numerics.Interval

def points (a : Array Float) (n : UInt64) : Array Interval :=
  LeanExe.build n fun i => point a[i.toNat]!

/-- Velocity of the antenna relative to the reference point, in body coordinates. -/
def spin (g b : Array Float) (r : Array Interval) : Array Interval :=
  LeanExe.build 3 fun i =>
    let j := (i + 1) % 3
    let k := (i + 2) % 3
    sub (mul (sub (point g[j.toNat]!) (point b[j.toNat]!)) r[k.toNat]!)
        (mul (sub (point g[k.toNat]!) (point b[k.toNat]!)) r[j.toNat]!)

def residual (z v R : Array Float) (w : Array Interval) : Array Interval :=
  LeanExe.build 3 fun i =>
    let d := LeanExe.loop 3 (point 0.0) fun k a =>
      add a (mul (point R[(3 * i + k).toNat]!) w[k.toNat]!)
    sub (point z[i.toNat]!) (add (point v[i.toNat]!) d)

/-- Entry (i,j) of the product R [u]×. -/
def rotateSkew (R : Array Float) (u : Array Interval) (i j : UInt64) : Interval :=
  let k := (j + 1) % 3
  let l := (j + 2) % 3
  sub (mul (point R[(3 * i + k).toNat]!) u[l.toNat]!)
      (mul (point R[(3 * i + l).toNat]!) u[k.toNat]!)

/-- Columns in order of position, velocity, local attitude, gyro bias, and accelerometer bias. -/
def jacobian (R : Array Float) (w r : Array Interval) : Array Interval :=
  LeanExe.build 45 fun t =>
    let i := t / 15
    let j := t % 15
    if j < 6 then (if j == i + 3 then point 1.0 else point 0.0)
    else if j < 9 then neg (rotateSkew R w i (j - 6))
    else if j < 12 then rotateSkew R r i (j - 9)
    else point 0.0

/-- P Hᵀ for the full prior covariance P. -/
def crossCov (p h : Array Interval) : Array Interval :=
  LeanExe.build 45 fun t =>
    LeanExe.loop 15 (point 0.0) fun k a =>
      add a (mul p[(15 * (t / 3) + k).toNat]! h[(15 * (t % 3) + k).toNat]!)

/-- H C + V for cross-covariance C and measurement noise V. -/
def innovationCov (h c : Array Interval) (noise : Array Float) : Array Interval :=
  LeanExe.build 9 fun t =>
    let a := LeanExe.loop 15 (point 0.0) fun k s =>
      add s (mul h[(15 * (t / 3) + k).toNat]! c[(3 * k + t % 3).toNat]!)
    add a (point noise[t.toNat]!)

end Imu.Observation
