module

public import Imu.Input
public import Imu.Positive

@[expose] public section
namespace Imu.Storage
open Library.Numerics.Bounds Library.Numerics.Interval

abbrev Output := UInt64 × Array Float

def fail (code : UInt64) : Output := (code, #[])

def all (flags : Array Interval) (n : UInt64) : Bool :=
  LeanExe.loop n true fun i ok => ok && flags[i.toNat]!.status == 0

def within (bounds : Array Interval) (n : UInt64) (limit : Float) : Bool :=
  LeanExe.loop n true fun i ok => ok && bounds[i.toNat]!.hi ≤ limit

def parameters (scales : Array Float) (limit : Float) : Bool :=
  if sizedFinite scales 15 && finite limit && 0.0 ≤ limit && limit < 1.0 then
    LeanExe.loop 15 true fun i ok => ok && 0.0 < scales[i.toNat]!
  else false

def center (a : Interval) : Float := 0.5*a.lo + 0.5*a.hi

def endpoints (lo hi : Array Float) (n : UInt64) : Array Interval :=
  LeanExe.build n fun i => make lo[i.toNat]! hi[i.toNat]!

/-- Entries 15–17 are corrected velocities, with scales from coordinates 3–5. -/
def spread (a : Array Interval) (s : Array Float) : Array Interval :=
  LeanExe.build 18 fun i =>
    let e := a[i.toNat]!
    let k := if i < 15 then i else i - 12
    div (Library.Numerics.Interval.abs (sub e (point (center e)))) (point s[k.toNat]!)

def correction (lo hi s : Array Float) (limit : Float) : Output :=
  if sizedFinite lo 18 && sizedFinite hi 18 && parameters s limit then
    let a := endpoints lo hi 18
    let r := spread a s
    if all r 18 then
      if within r 18 limit then (0, LeanExe.build 18 fun i => center a[i.toNat]!)
      else fail 3
    else fail 2
  else fail 1

def entry (a : Array Interval) (i j : UInt64) : Interval :=
  if i < j then a[(15*j+i).toNat]! else a[(15*i+j).toNat]!

def diagonal (a : Array Interval) (s : Array Float) : Array Interval :=
  LeanExe.build 15 fun i =>
    let r := LeanExe.loop 15 (point 0.0) fun j acc =>
      let e := entry a i j
      let deviation := Library.Numerics.Interval.abs (sub e (point (center e)))
      add acc (div deviation (point s[j.toNat]!))
    add (point (center (entry a i i))) (mul (point s[i.toNat]!) r)

def relative (a d : Array Interval) : Array Interval :=
  LeanExe.build 15 fun i =>
    let b := point d[i.toNat]!.hi
    div (sub b (entry a i i)) b

def stored (a d : Array Interval) : Array Float :=
  LeanExe.build 225 fun t =>
    let i := t / 15
    let j := t % 15
    if i == j then d[i.toNat]!.hi else center (entry a i j)

def retain (a : Array Interval) (s : Array Float) (limit : Float) : Output :=
  let d := diagonal a s
  if all d 15 then
    let r := relative a d
    if all r 15 then
      if within r 15 limit then
        let b := stored a d
        if positive b 15 then (0, b) else fail 4
      else fail 3
    else fail 2
  else fail 2

def covariance (lo hi s : Array Float) (limit : Float) : Output :=
  if sizedFinite lo 225 && sizedFinite hi 225 && parameters s limit then
    if Demos.Gate.symmetric lo 15 && Demos.Gate.symmetric hi 15 then
      retain (endpoints lo hi 225) s limit
    else fail 1
  else fail 1

def dotRows (a b : Array Interval) : Array Interval :=
  LeanExe.build 225 fun t =>
    LeanExe.loop 15 (point 0.0) fun k acc =>
      add acc (mul a[(15*(t/15)+k).toNat]! b[(15*(t%15)+k).toNat]!)

def transform (t p : Array Float) : Array Interval :=
  let a := Observation.points t 225
  dotRows (dotRows a (Observation.points p 225)) a

def transport (t p s : Array Float) (limit : Float) : Output :=
  if sizedFinite t 225 && positive p 15 && parameters s limit then
    retain (transform t p) s limit
  else fail 1

end Imu.Storage
