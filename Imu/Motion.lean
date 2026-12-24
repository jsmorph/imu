module

public import Imu.Input
public import Imu.Positive

@[expose] public section

namespace Imu.Motion

structure V3 where
  x : Float
  y : Float
  z : Float

structure Quaternion where
  w : Float
  x : Float
  y : Float
  z : Float

@[inline] def atF (a : Array Float) (i : UInt64) := a[i.toNat]!

@[inline] def triple (a : Array Float) (i : UInt64) : V3 :=
  ⟨atF a i, atF a (i+1), atF a (i+2)⟩

@[inline] def attitude (x : Array Float) : Quaternion :=
  ⟨atF x 6, atF x 7, atF x 8, atF x 9⟩

@[inline] def lengthSq (v : V3) := v.x*v.x + v.y*v.y + v.z*v.z

def unit (q : Quaternion) : Bool :=
  let n := q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z
  (n - 1.0).abs ≤ 1.0e-12

def stateOK (x : Array Float) : Bool :=
  if sizedFinite x 16 then unit (attitude x) else false

/-- At z = α² these series approximate (1−cos α)/α² and (α−sin α)/α³.
The constant terms also cover α = 0. -/
def coefficients (z : Float) : Float × Float :=
  LeanExe.loop 9 (0.0, 0.0) fun i p =>
    let n := (18 - 2*i).toFloat
    ((1.0 - z*p.1) / (n * (n-1.0)), (1.0 - z*p.2) / (n * (n+1.0)))

def normalize (q : Quaternion) : Quaternion :=
  let n := (q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z).sqrt
  ⟨q.w/n, q.x/n, q.y/n, q.z/n⟩

def advance (q : Quaternion) (u : V3) (scale : Float) : Quaternion :=
  let half := 0.5 * scale
  let a2 := half * half * lengthSq u
  let k := coefficients a2
  let c := 1.0 - a2*k.1
  let s := half * (1.0 - a2*k.2)
  let x := s*u.x
  let y := s*u.y
  let z := s*u.z
  normalize ⟨q.w*c - q.x*x - q.y*y - q.z*z,
             q.w*x + q.x*c + q.y*z - q.z*y,
             q.w*y - q.x*z + q.y*c + q.z*x,
             q.w*z + q.x*y - q.y*x + q.z*c⟩

def matrix (q : Quaternion) : Array Float :=
  #[1.0 - 2.0*(q.y*q.y + q.z*q.z), 2.0*(q.x*q.y - q.w*q.z), 2.0*(q.x*q.z + q.w*q.y),
    2.0*(q.x*q.y + q.w*q.z), 1.0 - 2.0*(q.x*q.x + q.z*q.z), 2.0*(q.y*q.z - q.w*q.x),
    2.0*(q.x*q.z - q.w*q.y), 2.0*(q.y*q.z + q.w*q.x), 1.0 - 2.0*(q.x*q.x + q.y*q.y)]

def rotation (x : Array Float) : Array Float :=
  if stateOK x then matrix (attitude x) else #[]

def rotationRow (r : Array Float) (i : UInt64) (v : V3) : Float :=
  atF r (3*i)*v.x + atF r (3*i+1)*v.y + atF r (3*i+2)*v.z

def move (x r : Array Float) (q : Quaternion) (f : V3) (dt gravity : Float) : Array Float :=
  let ax := rotationRow r 0 f
  let ay := rotationRow r 1 f
  let az := rotationRow r 2 f + gravity
  let h := 0.5 * dt * dt
  #[atF x 0 + dt*atF x 3 + h*ax, atF x 1 + dt*atF x 4 + h*ay, atF x 2 + dt*atF x 5 + h*az,
    atF x 3 + dt*ax, atF x 4 + dt*ay, atF x 5 + dt*az,
    q.w, q.x, q.y, q.z, atF x 10, atF x 11, atF x 12, atF x 13, atF x 14, atF x 15]

end Imu.Motion
