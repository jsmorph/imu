module

public import Imu.Observation

@[expose] public section

/-! A check of a covariance of binary64 values: a row-major `d × d` array with `1 ≤ d ≤ 15`,
finite entries, symmetric entries, and `d` pivots of symmetric elimination in interval arithmetic,
each with status 0 and a positive lower end.  The elimination updates one array of `d·d` interval
points in place and forms no right side. -/

namespace Imu
open Library.Numerics.Interval

namespace Positive

/-- Step `k` of the elimination with the pivot `p`, in place: each entry `(i, j)` with `k < i` and
`k < j` becomes `a[i, j] - (a[i, k] / p) a[j, k]`.  The step changes no entry of column `k`, so
the two entries of column `k` that it reads are those of the array before the step. -/
def trailingUpdate (m : Array Interval) (d k : UInt64) (p : Interval) : Array Interval :=
  LeanExe.loop (d * d) m fun t m =>
    if k < t / d && k < t % d then
      m.set! t.toNat
        (sub m[t.toNat]! (mul (div m[(t / d * d + k).toNat]! p) m[(t % d * d + k).toNat]!))
    else m

/-- Pivot `k`: after accepted pivots, accept the diagonal interval `p` of row `k` when it has
status 0 and a positive lower end, and eliminate with it.  A rejected pivot ends the elimination
with `false`. -/
def pivotStep (d k : UInt64) (s : Bool × Array Interval) : Bool × Array Interval :=
  if s.1 then
    let p := s.2[(k * d + k).toNat]!
    if p.status == 0 && 0.0 < p.lo then (true, trailingUpdate s.2 d k p) else (false, s.2)
  else s

end Positive

/-- Whether `a` holds a `d × d` matrix in row-major order with `1 ≤ d ≤ 15` whose entries are
finite and symmetric and whose `d` pivots of interval elimination are accepted and positive. -/
def positive (a : Array Float) (d : UInt64) : Bool :=
  if 1 ≤ d && d ≤ 15 && a.size.toUInt64 == d * d then
    if Demos.Gate.allFinite a (d * d) && Demos.Gate.symmetric a d then
      (LeanExe.loop d (true, Observation.points a (d * d)) fun k s => Positive.pivotStep d k s).1
    else false
  else false

end Imu
