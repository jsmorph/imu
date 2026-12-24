import Imu.Velocity

private def number (s : String) : IO Float := do
  let some n := s.toNat? | throw (IO.userError s!"Invalid word {s}")
  if n ≥ 2 ^ 64 then throw (IO.userError "Word exceeds UInt64")
  return Float.ofBits n.toUInt64

private def vector (s : String) : IO (Array Float) := do
  if s.isEmpty then return #[]
  return (← (s.splitOn ",").mapM number).toArray

private def words (xs : Array Float) : String :=
  "[" ++ String.intercalate "," (xs.toList.map fun x => toString x.toBits) ++ "]"

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let [v, R, g, b, r, z, p, n, t] := line.trimAscii.toString.splitOn "|"
      | throw (IO.userError "Wrong number of arguments")
    let out := Imu.velocity (← vector v) (← vector R) (← vector g) (← vector b)
      (← vector r) (← vector z) (← vector p) (← vector n) (← number t)
    IO.println s!"{out.status}\n{out.verdict}\n{out.lo.toBits}\n{out.hi.toBits}"
    IO.println (words out.lower)
    IO.println (words out.upper)
