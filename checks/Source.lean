import Imu.Velocity
import Imu.Fusion

private def number (s : String) : IO Float := do
  let some n := s.toNat? | throw (IO.userError s!"Invalid word {s}")
  if n ≥ 2 ^ 64 then throw (IO.userError "Word exceeds UInt64")
  return Float.ofBits n.toUInt64

private def vector (s : String) : IO (Array Float) := do
  if s.isEmpty then return #[]
  return (← (s.splitOn ",").mapM number).toArray

private def words (xs : Array Float) : String :=
  "[" ++ String.intercalate "," (xs.toList.map fun x => toString x.toBits) ++ "]"

private def step (out : UInt64 × Array Float × Array Float) : IO Unit := do
  IO.println out.1
  IO.println (words out.2.1)
  IO.println (words out.2.2)

private def change (out : Imu.Fusion.Change) : IO Unit := do
  IO.println s!"{out.stage}\n{out.reason}\n{out.lo.toBits}\n{out.hi.toBits}"
  IO.println (words out.state)
  IO.println (words out.prior)

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn "|" with
    | [x] => IO.println (words (Imu.Motion.rotation (← vector x)))
    | [x,c] => step (Imu.Motion.inject (← vector x) (← vector c))
    | [x,f,g,t] =>
      step (Imu.Motion.predict (← vector x) (← vector f) (← vector g) (← number t))
    | [op,a,b,s,t] =>
      let f ← match op with
        | "correction" => pure Imu.Storage.correction
        | "covariance" => pure Imu.Storage.covariance
        | "transport" => pure Imu.Storage.transport
        | _ => throw (IO.userError s!"Unknown operation {op}")
      let out := f (← vector a) (← vector b) (← vector s) (← number t)
      IO.println out.1
      IO.println (words out.2)
    | ["propagate",x,p,a,b,dt,l] =>
      change (Imu.Fusion.propagate (← vector x) (← vector p) (← vector a) (← vector b)
        (← number dt) (← number l))
    | ["observe",x,p,g,r,z,n,t,l] =>
      change (Imu.Fusion.observe (← vector x) (← vector p) (← vector g) (← vector r)
        (← vector z) (← vector n) (← number t) (← number l))
    | [v, R, g, b, r, z, p, n, t] =>
      let out := Imu.velocity (← vector v) (← vector R) (← vector g) (← vector b)
        (← vector r) (← vector z) (← vector p) (← vector n) (← number t)
      IO.println s!"{out.status}\n{out.verdict}\n{out.lo.toBits}\n{out.hi.toBits}"
      IO.println (words out.lower)
      IO.println (words out.upper)
    | _ => throw (IO.userError "Wrong number of arguments")
