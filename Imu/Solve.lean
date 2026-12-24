module

public import Library.Numerics.LinearAlgebra.Symmetric.Program

@[expose] public section

namespace Imu.Update
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric

/-- Three pivots of the 18 × 18 joint interval matrix of `s` (3 × 3), `c` (15 × 3), and `p`
(15 × 15), each in row-major order, with the right side `[-e; 0]` of `e` (3). -/
def solve (s c p e : Array Interval) : Elim :=
  let a := LeanExe.build 324 fun t =>
    let i := t / 18
    let j := t % 18
    if i < 3 then
      if j < 3 then s[(3 * i + j).toNat]! else c[(3 * (j - 3) + i).toNat]!
    else if j < 3 then c[(3 * (i - 3) + j).toNat]!
    else p[(15 * (i - 3) + (j - 3)).toNat]!
  let r := LeanExe.build 18 fun i => if i < 3 then neg e[i.toNat]! else point 0.0
  reduceBlock 18 3 ⟨0, a, r, point 0.0⟩

end Imu.Update
