module

public import Imu.Motion

@[expose] public section

namespace Imu.Motion
open Library.Numerics.Bounds

@[inline] def component (v : V3) (i : UInt64) : Float :=
  if i == 0 then v.x else if i == 1 then v.y else v.z

def crossEntry (v : V3) (i j : UInt64) : Float :=
  if i == j then 0.0
  else if i == 0 then (if j == 1 then -v.z else v.y)
  else if i == 1 then (if j == 0 then v.z else -v.x)
  else if j == 0 then -v.y else v.x

/-- F Δt for the local nonrotating trial, with gravity constant. -/
def differential (r : Array Float) (u f : V3) (dt : Float) : Array Float :=
  LeanExe.build 225 fun t =>
    let i := t / 15
    let j := t % 15
    if i < 3 then (if j == i + 3 then dt else 0.0)
    else if i < 6 then
      if 6 ≤ j && j < 9 then
        let a := LeanExe.loop 3 0.0 fun k s =>
          s + atF r (3*(i-3)+k) * crossEntry f k (j-6)
        (-dt) * a
      else if 12 ≤ j then -dt * atF r (3*(i-3)+(j-12))
      else 0.0
    else if i < 9 then
      if 6 ≤ j && j < 9 then -dt * crossEntry u (i-6) (j-6)
      else if j == i + 3 then -dt else 0.0
    else 0.0

def transition (a : Array Float) : Array Float :=
  LeanExe.build 225 fun t =>
    let i := t / 15
    let j := t % 15
    let a2 := LeanExe.loop 15 0.0 fun k s =>
      s + atF a (15*i+k) * atF a (15*k+j)
    (if i == j then 1.0 else 0.0) + (atF a t + 0.5*a2)

def resetMatrix (d : V3) : Array Float :=
  let z := lengthSq d
  let k := coefficients z
  LeanExe.build 225 fun t =>
    let i := t / 15
    let j := t % 15
    let id := if i == j then 1.0 else 0.0
    if 6 ≤ i && i < 9 && 6 ≤ j && j < 9 then
      let square := component d (i-6) * component d (j-6) - id*z
      id - k.1 * crossEntry d (i-6) (j-6) + k.2*square
    else id

def midpoint (a b x : Array Float) (i : UInt64) : Float :=
  0.5 * atF a i + 0.5 * atF b i - atF x (10+i)

def failed (status : UInt64) : UInt64 × Array Float × Array Float :=
  (status, #[], #[])

def candidate (x a : Array Float) : UInt64 × Array Float × Array Float :=
  if stateOK x && sizedFinite a 225 then (0, x, a) else failed 3

/-- State order is p, v, scalar-first q, gyro bias, accelerometer bias.  Each
endpoint reading has three rates and three specific forces in body axes. -/
def predict (x first last : Array Float) (dt : Float) : UInt64 × Array Float × Array Float :=
  if stateOK x && sizedFinite first 6 && sizedFinite last 6 && finite dt && 0.0 < dt &&
      dt ≤ 0.005 then
    let u := V3.mk (midpoint first last x 0) (midpoint first last x 1) (midpoint first last x 2)
    let f := V3.mk (midpoint first last x 3) (midpoint first last x 4) (midpoint first last x 5)
    if lengthSq u * dt * dt ≤ 1.0 then
      let q := attitude x
      let half := advance q u (0.5*dt)
      if unit half then
        let r := matrix half
        let y := move x r (advance q u dt) f dt 9.80665
        let a := transition (differential r u f dt)
        candidate y a
      else failed 3
    else failed 2
  else failed 1

/-- The last three values of c already include the velocity increment. -/
def inject (x c : Array Float) : UInt64 × Array Float × Array Float :=
  if stateOK x && sizedFinite c 18 then
    let d := triple c 6
    if lengthSq d ≤ 1.0 then
      let q := advance (attitude x) d 1.0
      let y := #[atF x 0 + atF c 0, atF x 1 + atF c 1, atF x 2 + atF c 2,
                 atF c 15, atF c 16, atF c 17, q.w, q.x, q.y, q.z,
                 atF x 10 + atF c 9, atF x 11 + atF c 10, atF x 12 + atF c 11,
                 atF x 13 + atF c 12, atF x 14 + atF c 13, atF x 15 + atF c 14]
      candidate y (resetMatrix d)
    else failed 2
  else failed 1

end Imu.Motion
