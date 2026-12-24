module

public import Imu.Compiled
public import Verified.BoundFacts

@[expose] public section

namespace Imu
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric

theorem pivot_bound (step : UInt64) (e : Elim) :
    compiled.elimStep.bound (18, step, ⟨e⟩) ≤ 8320 := by
  rw [compiled.elimStep.bound_eq]
  split_ifs <;> decide +kernel

theorem three_bound (e : Elim) : compiled.reduceBlock.bound (18, 3, ⟨e⟩) ≤ 24960 := by
  rw [compiled.reduceBlock.bound_eq]
  split
  · have h := Verified.loopCost_le (CA := fun _ => 0) (C := fun _ => true)
      (BA := fun k a => compiled.elimStep.bound (18, k, ⟨a⟩)) (F := elimStep 18)
      (fun _ _ => True) (fun _ => 8320)
      (fun k a _ => by simpa only [Nat.zero_add, ↓reduceIte] using pivot_bound (UInt64.ofNat k) a)
      (fun _ _ _ _ => trivial) (n := 3) (I := e) trivial
    rw [Verified.sumBelow_const] at h
    exact h
  · exact Nat.zero_le _

theorem solve_bound (s c p e : Array Interval) :
    compiled.solve.bound (s, c, p, e) ≤ 33280 := by
  rw [compiled.solve.bound_eq]
  change _ ≤ 7832 + (488 + 24960)
  refine Nat.add_le_add (by decide +kernel) (Nat.add_le_add (by decide +kernel) (three_bound _))

theorem release_bound (v : Array Float) (e : Elim) (l h : Float) :
    compiled.release.bound (v, e, l, h) ≤ 9888 := by
  rw [compiled.release.bound_eq, compiled.extract.bound_eq, compiled.withhold.bound_eq]
  split <;> decide +kernel

theorem finish_bound (v : Array Float) (e : Elim) (g : Float) :
    compiled.finish.bound (v, e, g) ≤ 9888 := by
  rw [compiled.finish.bound_eq]
  simp only [compiled.withhold.bound_eq]
  split_ifs
  · exact release_bound ..
  all_goals decide +kernel

theorem correct_bound (v R g b r z p n : Array Float) (t : Float) :
    compiled.correct.bound (v, R, g, b, r, z, p, n, t) ≤ 51552 := by
  rw [compiled.correct.bound_eq, compiled.points.bound_eq, compiled.spin.bound_eq,
    compiled.residual.bound_eq, compiled.jacobian.bound_eq, compiled.points.bound_eq,
    compiled.crossCov.bound_eq, compiled.innovationCov.bound_eq]
  have h (a b : ℕ) (ha : a ≤ 33280) (hb : b ≤ 9888) :
      128 + (128 + (128 + (1136 + (5456 + (1136 + (272 + (a + b))))))) ≤ 51552 := by omega
  apply h
  · exact solve_bound ..
  · exact finish_bound ..

theorem positive_bound (a : Array Float) (d : UInt64) :
    compiled.positive.bound (a, d) ≤ Verified.blockCost ((d * d).toNat * 3) := by
  rw [compiled.positive.bound_eq, compiled.points.bound_eq]
  split_ifs <;> simp

abbrev Arguments := Array Float × Array Float × Array Float × Array Float ×
  Array Float × Array Float × Array Float × Array Float × Float

/-- Upper bound on the increase of the heap top during one velocity call, in bytes. -/
theorem velocity_bound (x : Arguments) : compiled.velocity.bound x ≤ 57280 := by
  obtain ⟨v, R, g, b, r, z, p, n, t⟩ := x
  have pp : compiled.positive.bound (p, 15) ≤ 5456 := positive_bound p 15
  have pn : compiled.positive.bound (n, 3) ≤ 272 := positive_bound n 3
  have post := correct_bound v R g b r z p n t
  rw [compiled.velocity.bound_eq]
  simp only [compiled.withhold.bound_eq, Verified.blockCost_eq, UInt64.reduceToNat]
  split_ifs <;> omega

end Imu
