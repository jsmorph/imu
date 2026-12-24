module

public import Imu.Observation
public import Imu.ObservationModel
public import LeanExe.Dialect.Lemmas
public import Library.Numerics.Filters.Kalman.Soundness

@[expose] public section

namespace Imu.Observation
open Imu.Geometry LeanExe.Dialect Library.Numerics.Interval Matrix
open Library.Numerics.Filters.Kalman (binary64_laws realOf)

set_option exponentiation.threshold 4096

noncomputable def vec (a : Array Float) : Vec3 := fun i => realOf a[i.val]!

noncomputable def mat (m n : ℕ) (a : Array Float) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => realOf a[n * i.val + j.val]!

def Covers {m n : ℕ} (a : Array Interval) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, Encloses a[n * i.val + j.val]! (A i j)

def Covers3 (a : Array Interval) (x : Vec3) : Prop := ∀ i, Encloses a[i.val]! (x i)

abbrev ix {n : ℕ} (i : Fin n) := i.val.toUInt64

theorem zero : Encloses (point 0.0) 0 := by
  exact (show realOf 0.0 = 0 from zero_lit_value.2) ▸ binary64_laws.pt 0.0

theorem one : Encloses (point 1.0) 1 := by
  exact (show realOf 1.0 = 1 from one_value.2) ▸ binary64_laws.pt 1.0

theorem sum_encloses {n : UInt64} (f : UInt64 → Interval) (x : Fin n.toNat → ℝ)
    (step : ∀ i, Encloses (f (ix i)) (x i)) :
    Encloses (LeanExe.loop n (point 0.0) fun k a => add a (f k)) (∑ i, x i) := by
  rw [Finset.sum_fin_eq_sum_range]
  let g := fun i => if h : i < n.toNat then x ⟨i,h⟩ else 0
  refine loop_induction (n := n)
    (P := fun k v => Encloses v (∑ i ∈ Finset.range k, g i)) ?_ ?_
  · simpa using zero
  · intro i v hi hv
    rw [Finset.sum_range_succ, show g i = x ⟨i,hi⟩ by simp [g, hi]]
    exact encloses_add hv (step ⟨i,hi⟩)

theorem points_get (a : Array Float) (n : UInt64) (i : ℕ) (hi : i < n.toNat) :
    Encloses (points a n)[i]! (realOf a[i]!) := by
  unfold points
  rw [build_get hi, UInt64.toNat_ofNat_of_lt' (hi.trans n.toNat_lt_size)]
  exact binary64_laws.pt _

theorem points_vec (a : Array Float) : Covers3 (points a 3) (vec a) :=
  fun i => points_get a 3 i.val i.isLt

theorem points_prior (a : Array Float) : Covers (points a 225) (mat 15 15 a) := by
  intro i j
  exact points_get a 225 _ (by change 15 * i.val + j.val < 225; omega)

private theorem row3 : ∀ i j : Fin 3,
    (3 * ix i + ix j).toNat = 3 * i.val + j.val ∧ (ix i).toNat = i.val := by decide +kernel

theorem spin_covers (g b : Array Float) {r : Array Interval} {arm : Vec3}
    (hr : Covers3 r arm) : Covers3 (spin g b r) ((vec g - vec b) ⨯₃ arm) := by
  intro i
  unfold spin
  rw [build_get (show i.val < (3 : UInt64).toNat from i.isLt), cross_apply]
  have ht (j k : Fin 3) := encloses_mul
    (encloses_sub (binary64_laws.pt g[j.val]!) (binary64_laws.pt b[j.val]!)) (hr k)
  fin_cases i
  · exact encloses_sub (ht 1 2) (ht 2 1)
  · exact encloses_sub (ht 2 0) (ht 0 2)
  · exact encloses_sub (ht 0 1) (ht 1 0)

theorem residual_covers (z v R : Array Float) {w : Array Interval} {u : Vec3}
    (hw : Covers3 w u) :
    Covers3 (residual z v R w) (vec z - (vec v + mat 3 3 R *ᵥ u)) := by
  intro i
  unfold residual
  rw [build_get (show i.val < (3 : UInt64).toNat from i.isLt)]
  change Encloses (sub (point z[(ix i).toNat]!) (add (point v[(ix i).toNat]!) _))
    (realOf z[i.val]! - (realOf v[i.val]! + (mat 3 3 R *ᵥ u) i))
  rw [(row3 i i).2]
  refine encloses_sub (binary64_laws.pt _) (encloses_add (binary64_laws.pt _) ?_)
  unfold mulVec dotProduct
  refine sum_encloses (n := 3) _ _ fun k => ?_
  rw [(row3 i k).1, (row3 k k).2]
  exact encloses_mul (binary64_laws.pt _) (hw k)

theorem rotateSkew_covers (R : Array Float) {w : Array Interval} {u : Vec3}
    (hw : Covers3 w u) (i j : Fin 3) :
    Encloses (rotateSkew R w (ix i) (ix j)) ((mat 3 3 R * skew u) i j) := by
  have ht (k l : Fin 3) :
      Encloses (mul (point R[(3 * ix i + ix k).toNat]!) w[(ix l).toNat]!)
        (mat 3 3 R i k * u l) := by
    rw [(row3 i k).1, (row3 l l).2]
    exact encloses_mul (binary64_laws.pt _) (hw l)
  fin_cases j
  · convert encloses_sub (ht 1 2) (ht 2 1) using 1
    · rfl
    simp [Matrix.mul_apply, skew, Fin.sum_univ_three]
    ring
  · convert encloses_sub (ht 2 0) (ht 0 2) using 1
    · rfl
    simp [Matrix.mul_apply, skew, Fin.sum_univ_three]
    ring
  · convert encloses_sub (ht 0 1) (ht 1 0) using 1
    · rfl
    simp [Matrix.mul_apply, skew, Fin.sum_univ_three]
    ring

private theorem design_index : ∀ (i : Fin 3) (j : Fin 15),
    15 * i.val + j.val < (45 : UInt64).toNat ∧
    (15 * i.val + j.val).toUInt64 / 15 = ix i ∧
    (15 * i.val + j.val).toUInt64 % 15 = ix j ∧
    (ix j < 6 ↔ j.val < 6) ∧ (ix j = ix i + 3 ↔ j.val = i.val + 3) ∧
    (ix j < 9 ↔ j.val < 9) ∧ (ix j < 12 ↔ j.val < 12) ∧
    (6 ≤ j.val → j.val < 9 → ix j - 6 = ix (axisIndex j)) ∧
    (9 ≤ j.val → j.val < 12 → ix j - 9 = ix (axisIndex j)) := by decide +kernel

theorem jacobian_covers (R : Array Float) {w r : Array Interval} {g b arm : Vec3}
    (hw : Covers3 w ((g - b) ⨯₃ arm)) (hr : Covers3 r arm) :
    Covers (jacobian R w r) (design (mat 3 3 R) g b arm) := by
  intro i j
  obtain ⟨bound, row, col, lt6, vel, lt9, lt12, att, bias⟩ := design_index i j
  unfold jacobian design
  rw [build_get bound]
  simp only [row, col, lt6, beq_iff_eq, vel, lt9, lt12]
  split
  · split
    · exact one
    · exact zero
  · split
    · rw [att (by omega) (by omega)]
      exact encloses_neg (rotateSkew_covers R hw i (axisIndex j))
    · split
      · rw [bias (by omega) (by omega)]
        exact rotateSkew_covers R hr i (axisIndex j)
      · exact zero

private theorem cross_index : ∀ (i : Fin 15) (j : Fin 3),
    3 * i.val + j.val < (45 : UInt64).toNat ∧
    (3 * i.val + j.val).toUInt64 / 3 = ix i ∧
    (3 * i.val + j.val).toUInt64 % 3 = ix j ∧
    (3 * ix i + ix j).toNat = 3 * i.val + j.val := by decide +kernel

private theorem obs_index : ∀ (i j : Fin 3),
    3 * i.val + j.val < (9 : UInt64).toNat ∧
    (3 * i.val + j.val).toUInt64 / 3 = ix i ∧
    (3 * i.val + j.val).toUInt64 % 3 = ix j ∧
    (3 * i.val + j.val).toUInt64.toNat = 3 * i.val + j.val := by decide +kernel

private theorem prior_index : ∀ (i j : Fin 15),
    (15 * ix i + ix j).toNat = 15 * i.val + j.val := by decide +kernel

private theorem h_index : ∀ (i : Fin 3) (j : Fin 15),
    (15 * ix i + ix j).toNat = 15 * i.val + j.val := by decide +kernel

theorem cross_covers {p h : Array Interval} {P : Matrix (Fin 15) (Fin 15) ℝ} {H : Design}
    (hp : Covers p P) (hh : Covers h H) : Covers (crossCov p h) (P * Hᵀ) := by
  intro i j
  obtain ⟨bound, row, col, _⟩ := cross_index i j
  unfold crossCov
  rw [build_get bound, row, col, Matrix.mul_apply]
  refine sum_encloses (n := 15) _ _ fun k => ?_
  rw [prior_index i k, h_index j k]
  exact encloses_mul (hp i k) (hh j k)

theorem innovationCov_covers {h c : Array Interval} {H : Design} {C : Matrix (Fin 15) (Fin 3) ℝ}
    (hh : Covers h H) (hc : Covers c C) (noise : Array Float) :
    Covers (innovationCov h c noise) (H * C + mat 3 3 noise) := by
  intro i j
  obtain ⟨bound, row, col, atNoise⟩ := obs_index i j
  unfold innovationCov
  rw [build_get bound, row, col, atNoise, Matrix.add_apply, Matrix.mul_apply]
  refine encloses_add (sum_encloses (n := 15) _ _ fun k => ?_) (binary64_laws.pt _)
  rw [h_index i k, (cross_index k j).2.2.2]
  exact encloses_mul (hh i k) (hc k j)

end Imu.Observation
