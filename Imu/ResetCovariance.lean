module

public import Imu.Reset
public import Imu.ObservationModel

@[expose] public section

/-! The reset of a covariance and of an upper bound on it.

For every real `J`, a positive semidefinite `B - P` gives a positive semidefinite
`J B Jᵀ - J P Jᵀ`.  Limits `B k k - P k k ≤ β k` on the added variances then bound every entry
of that difference, cross entries included, by `γ i * γ j` with `γ i = ∑ k, |J i k| * √(β k)`,
since a positive semidefinite `D` has `|D k l| ≤ √(D k k * D l l)`.  With `J = I` each cross
entry of `B - P` lies within `√(β i * β j)`.

The reset matrix `reset A` has `A` on the attitude coordinates 6, 7, and 8 of the 15-coordinate
error and the identity elsewhere, and `reset_cov_apply` gives each entry of
`reset A * P * (reset A)ᵀ`: entries outside the attitude rows and columns are unchanged, and
each attitude row or column is multiplied by `A`.  `det Jr(d) = 2 (1 - cos α) / α²` for `d ≠ 0`
and `Jr(0) = I`, so `Jr(d)` and `reset (Jr d)` are invertible for `α < 2π`, and the reset of a
positive definite covariance is positive definite.

The theorems concern exact real matrices.  A binary64 reset needs enclosures of `J B Jᵀ` and a
stored matrix above them, for which `Imu.RowBound` applies. -/

namespace Imu.Reset
open Matrix Real Finset
open Imu.Geometry Imu.Observation

/-- A congruence keeps an upper bound: `B - P ⪰ 0` gives `J B Jᵀ - J P Jᵀ ⪰ 0`. -/
theorem sub_congr {m n : ℕ} {P B : Matrix (Fin n) (Fin n) ℝ} (h : (B - P).PosSemidef)
    (J : Matrix (Fin m) (Fin n) ℝ) : (J * B * Jᵀ - J * P * Jᵀ).PosSemidef := by
  have := h.mul_mul_conjTranspose_same J
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at this

/-- An entry of a positive semidefinite matrix satisfies `D k l ^ 2 ≤ D k k * D l l`. -/
theorem sq_entry_le {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) (k l : Fin n) :
    D k l ^ 2 ≤ D k k * D l l := by
  have hs : D l k = D k l := by
    have := congrFun (congrFun hD.isHermitian.eq k) l
    simpa [conjTranspose_apply] using this
  by_cases hkl : k = l
  · subst hkl; nlinarith
  have q : ∀ t : ℝ, 0 ≤ D k k * (t * t) + 2 * D k l * t + D l l := fun t => by
    have := hD.dotProduct_mulVec_nonneg (t • Pi.single k 1 + Pi.single l 1)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_single_one, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, single_one_dotProduct, col_apply,
      smul_eq_mul, hs] at this
    linarith
  have := discrim_le_zero q
  unfold discrim at this
  nlinarith

theorem abs_entry_le {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) {β : Fin n → ℝ}
    (hβ : ∀ k, D k k ≤ β k) (k l : Fin n) : |D k l| ≤ √(β k) * √(β l) := by
  have hk := hD.diag_nonneg (i := k)
  have hl := hD.diag_nonneg (i := l)
  rw [← Real.sqrt_mul (hk.trans (hβ k))]
  apply Real.abs_le_sqrt
  calc D k l ^ 2 ≤ D k k * D l l := sq_entry_le hD k l
    _ ≤ β k * β l := mul_le_mul (hβ k) (hβ l) hl (hk.trans (hβ k))

/-- Every entry of `J D Jᵀ` for a positive semidefinite `D` with diagonal limits `β`. -/
theorem congr_entry_le {m n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    {β : Fin n → ℝ} (hβ : ∀ k, D k k ≤ β k) (J : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    |(J * D * Jᵀ) i j| ≤ (∑ k, |J i k| * √(β k)) * (∑ l, |J j l| * √(β l)) := by
  simp only [Matrix.mul_apply, transpose_apply]
  calc |∑ l, (∑ k, J i k * D k l) * J j l|
        ≤ ∑ l, (∑ k, |J i k| * (√(β k) * √(β l))) * |J j l| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun k _ => ?_)) (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_entry_le hD hβ k l) (abs_nonneg _)
      _ = (∑ k, |J i k| * √(β k)) * (∑ l, |J j l| * √(β l)) := by
          rw [sum_mul_sum, sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun k _ => by ring

/-- `det Jr(d) = (1 - k₂ α²)² + k₁² α²` with `k₁ = (1 - cos α)/α²` and `k₂ = (α - sin α)/α³`. -/
theorem det_jr (d : Vec3) :
    (jr d).det = (1 - (angle d - sin (angle d)) / angle d ^ 3 * angle d ^ 2) ^ 2 +
      ((1 - cos (angle d)) / angle d ^ 2) ^ 2 * angle d ^ 2 := by
  have hsq := angle_sq d
  rw [dot_fin3] at hsq
  rw [jr, det_fin_three]
  generalize (1 - cos (angle d)) / angle d ^ 2 = a
  generalize (angle d - sin (angle d)) / angle d ^ 3 = b
  rw [hsq]
  simp [skew]
  ring

theorem det_jr_pos {d : Vec3} (hd : angle d < 2 * π) : 0 < (jr d).det := by
  by_cases h0 : d = 0
  · subst h0; rw [jr_zero, det_one]; exact one_pos
  have ha := angle_ne h0
  have hpos : 0 < angle d := lt_of_le_of_ne (angle_nonneg d) (Ne.symm ha)
  have hc : cos (angle d) < 1 := lt_of_le_of_ne (cos_le_one _) fun e =>
    ha ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hd).1 e)
  rw [det_jr]
  have : 0 < ((1 - cos (angle d)) / angle d ^ 2) ^ 2 * angle d ^ 2 := by
    have : 0 < (1 - cos (angle d)) / angle d ^ 2 := div_pos (by linarith) (by positivity)
    positivity
  nlinarith [sq_nonneg (1 - (angle d - sin (angle d)) / angle d ^ 3 * angle d ^ 2)]

/-- `Jr(d)` is invertible for rotation angles below `2π`. -/
theorem isUnit_jr {d : Vec3} (hd : angle d < 2 * π) : IsUnit (jr d) :=
  (isUnit_iff_isUnit_det _).2 (det_jr_pos hd).ne'.isUnit

theorem det_jr_of_ne {d : Vec3} (hd : d ≠ 0) :
    (jr d).det = 2 * (1 - cos (angle d)) / angle d ^ 2 := by
  have ha := angle_ne hd
  rw [det_jr]
  field_simp
  linear_combination sin_sq_add_cos_sq (angle d)

/-- The attitude coordinates `6 + b` of the 15-coordinate error. -/
def att (b : Fin 3) : Fin 15 := ⟨6 + b.val, by omega⟩

theorem att_injective : Function.Injective att := fun a b h => by
  simp only [att, Fin.mk.injEq] at h; omega

theorem filter_att : (univ.filter fun k : Fin 15 => 6 ≤ k.val ∧ k.val < 9) =
    univ.map ⟨att, att_injective⟩ := by decide

theorem sum_att (f : Fin 15 → ℝ) :
    (∑ k : Fin 15, if 6 ≤ k.val ∧ k.val < 9 then f k else 0) = ∑ b : Fin 3, f (att b) := by
  rw [← sum_filter, filter_att, sum_map]
  rfl

theorem axisIndex_att (b : Fin 3) : axisIndex (att b) = b := by
  ext; simp [axisIndex, att]; omega

theorem att_isAtt (b : Fin 3) : 6 ≤ (att b).val ∧ (att b).val < 9 := by
  simp [att]; omega

/-- The reset matrix: `A` on the attitude coordinates and the identity elsewhere. -/
noncomputable def reset (A : Mat3) : Matrix (Fin 15) (Fin 15) ℝ := fun i j =>
  if 6 ≤ i.val ∧ i.val < 9 then
    (if 6 ≤ j.val ∧ j.val < 9 then A (axisIndex i) (axisIndex j) else 0)
  else if i = j then 1 else 0

theorem reset_apply (A : Mat3) (i j : Fin 15) : reset A i j =
    if 6 ≤ i.val ∧ i.val < 9 then
      (if 6 ≤ j.val ∧ j.val < 9 then A (axisIndex i) (axisIndex j) else 0)
    else if i = j then 1 else 0 := rfl

theorem reset_mul_apply (A : Mat3) (M : Matrix (Fin 15) (Fin 15) ℝ) (i j : Fin 15) :
    (reset A * M) i j =
      if 6 ≤ i.val ∧ i.val < 9 then ∑ b, A (axisIndex i) b * M (att b) j else M i j := by
  rw [Matrix.mul_apply]
  simp_rw [reset_apply]
  split_ifs with hi
  · refine (sum_congr rfl fun k _ => ?_).trans
      ((sum_att fun k => A (axisIndex i) (axisIndex k) * M k j).trans ?_)
    · split_ifs <;> simp
    · simp only [axisIndex_att]
  · simp

theorem mul_reset_transpose_apply (A : Mat3) (M : Matrix (Fin 15) (Fin 15) ℝ) (i j : Fin 15) :
    (M * (reset A)ᵀ) i j =
      if 6 ≤ j.val ∧ j.val < 9 then ∑ c, M i (att c) * A (axisIndex j) c else M i j := by
  rw [Matrix.mul_apply]
  simp_rw [transpose_apply, reset_apply]
  split_ifs with hj
  · refine (sum_congr rfl fun k _ => ?_).trans
      ((sum_att fun k => M i k * A (axisIndex j) (axisIndex k)).trans ?_)
    · split_ifs <;> simp
    · simp only [axisIndex_att]
  · simp

/-- Every entry of the reset covariance: rows and columns outside the attitude block keep
their entries, and each attitude row or column is transformed by `A`. -/
theorem reset_cov_apply (A : Mat3) (P : Matrix (Fin 15) (Fin 15) ℝ) (i j : Fin 15) :
    (reset A * P * (reset A)ᵀ) i j =
      if 6 ≤ i.val ∧ i.val < 9 then
        if 6 ≤ j.val ∧ j.val < 9 then
          ∑ b, ∑ c, A (axisIndex i) b * P (att b) (att c) * A (axisIndex j) c
        else ∑ b, A (axisIndex i) b * P (att b) j
      else if 6 ≤ j.val ∧ j.val < 9 then ∑ c, P i (att c) * A (axisIndex j) c
      else P i j := by
  rw [mul_reset_transpose_apply]
  by_cases hi : 6 ≤ i.val ∧ i.val < 9 <;> by_cases hj : 6 ≤ j.val ∧ j.val < 9
  · rw [ite_eq_left hj, ite_eq_left hi, ite_eq_left hj]
    simp_rw [reset_mul_apply, ite_eq_left hi, sum_mul]
    exact sum_comm
  · rw [ite_eq_right hj, ite_eq_left hi, ite_eq_right hj, reset_mul_apply, ite_eq_left hi]
  · rw [ite_eq_left hj, ite_eq_right hi, ite_eq_left hj]
    simp_rw [reset_mul_apply, ite_eq_right hi]
  · rw [ite_eq_right hj, ite_eq_right hi, ite_eq_right hj, reset_mul_apply, ite_eq_right hi]


theorem reset_mul (A B : Mat3) : reset A * reset B = reset (A * B) := by
  ext i j
  rw [reset_mul_apply]
  by_cases hi : 6 ≤ i.val ∧ i.val < 9
  · rw [ite_eq_left hi, reset_apply, ite_eq_left hi, Matrix.mul_apply]
    by_cases hj : 6 ≤ j.val ∧ j.val < 9
    · rw [ite_eq_left hj]
      refine sum_congr rfl fun b _ => ?_
      rw [reset_apply, ite_eq_left (att_isAtt b), ite_eq_left hj, axisIndex_att]
    · rw [ite_eq_right hj]
      refine sum_eq_zero fun b _ => ?_
      rw [reset_apply, ite_eq_left (att_isAtt b), ite_eq_right hj, mul_zero]
  · rw [ite_eq_right hi, reset_apply, reset_apply, ite_eq_right hi, ite_eq_right hi]

theorem reset_one : reset 1 = 1 := by
  ext i j
  rw [reset_apply, show (1 : Matrix (Fin 15) (Fin 15) ℝ) i j = if i = j then 1 else 0 from
    Matrix.one_apply]
  by_cases hi : 6 ≤ i.val ∧ i.val < 9
  · rw [ite_eq_left hi]
    by_cases hj : 6 ≤ j.val ∧ j.val < 9
    · rw [ite_eq_left hj, Matrix.one_apply]
      congr 1
      apply propext
      constructor
      · intro h; ext; simp only [axisIndex, Fin.mk.injEq] at h; omega
      · intro h; rw [h]
    · rw [ite_eq_right hj]
      have : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right this]
  · rw [ite_eq_right hi]

theorem isUnit_reset {A : Mat3} (hA : IsUnit A) : IsUnit (reset A) := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨reset u, reset u⁻¹.val, ?_, ?_⟩, rfl⟩ <;>
    rw [reset_mul, ← reset_one] <;> simp

/-- Variance limits bound every cross entry of the difference of two covariances in the
positive semidefinite order. -/
theorem abs_sub_le_of_diag {n : ℕ} {P B : Matrix (Fin n) (Fin n) ℝ} (h : (B - P).PosSemidef)
    {β : Fin n → ℝ} (hβ : ∀ k, B k k - P k k ≤ β k) (i j : Fin n) :
    |B i j - P i j| ≤ √(β i) * √(β j) :=
  abs_entry_le h (fun k => hβ k) i j

/-- Propagation of an upper bound with variance limits through `J P Jᵀ`, for every entry. -/
theorem bound_congr {m n : ℕ} {P B : Matrix (Fin n) (Fin n) ℝ} (h : (B - P).PosSemidef)
    {β : Fin n → ℝ} (hβ : ∀ k, B k k - P k k ≤ β k) (J : Matrix (Fin m) (Fin n) ℝ) :
    (J * B * Jᵀ - J * P * Jᵀ).PosSemidef ∧
      ∀ i j, |(J * B * Jᵀ) i j - (J * P * Jᵀ) i j| ≤
        (∑ k, |J i k| * √(β k)) * (∑ l, |J j l| * √(β l)) := by
  refine ⟨sub_congr h J, fun i j => ?_⟩
  have e : J * B * Jᵀ - J * P * Jᵀ = J * (B - P) * Jᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have := congr_entry_le h (fun k => hβ k) J i j
  rwa [← e] at this

/-- An invertible congruence keeps positive definiteness. -/
theorem posDef_congr {n : ℕ} {P J : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hJ : IsUnit J) :
    (J * P * Jᵀ).PosDef := by
  have := hP.mul_mul_conjTranspose_same (B := J) (vecMul_injective_iff_isUnit.2 hJ)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- The reset `J = reset (Jr d)` for `α < 2π`: `J P Jᵀ` is positive definite, and an upper bound
`B` of `P` with variance limits `β` gives an upper bound `J B Jᵀ` of `J P Jᵀ` with every entry,
cross entries included, within `γ i * γ j` for `γ i = ∑ k, |J i k| * √(β k)`. -/
theorem reset_covariance {d : Vec3} (hd : angle d < 2 * π) {P B : Matrix (Fin 15) (Fin 15) ℝ}
    (hP : P.PosDef) (h : (B - P).PosSemidef) {β : Fin 15 → ℝ} (hβ : ∀ k, B k k - P k k ≤ β k) :
    let J := reset (jr d)
    (J * P * Jᵀ).PosDef ∧ (J * B * Jᵀ - J * P * Jᵀ).PosSemidef ∧
      ∀ i j, |(J * B * Jᵀ) i j - (J * P * Jᵀ) i j| ≤
        (∑ k, |J i k| * √(β k)) * (∑ l, |J j l| * √(β l)) := by
  intro J
  exact ⟨posDef_congr hP (isUnit_reset (isUnit_jr hd)), bound_congr h hβ J⟩

end Imu.Reset
