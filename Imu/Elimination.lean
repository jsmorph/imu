module

public import Demos.Gate.Mahalanobis
public import Demos.Navigation.Model

@[expose] public section

/-! The leading pivots of the symmetric elimination of `Demos.Gate.Model` on the joint matrix
`[[S, Cᵀ], [C, P]]` with the right side `[-e; 0]`.

The joint matrix holds `m` observation indices below `m` and `n` state indices from `m` to
`m + n - 1`, as functions of natural indices with zeros outside.  After `m` positive pivots of
`Demos.Gate.Model.elimA` and symmetric `S` and `P`, `S` is positive definite, the gain
`K = C S⁻¹` solves `K S = C`, the trailing block is `P - K Cᵀ`, the trailing right side is `K e`,
and `Demos.Gate.Model.quad` is `eᵀ S⁻¹ e`.  For `S = H P Hᵀ + V` and `C = P Hᵀ`, the trailing
block is the Joseph form, which has a nonnegative quadratic form for a nonnegative prior and
noise. -/

namespace Imu.Elimination
open Matrix Finset
open Demos.Gate.Model (Symm elimA elimR quad toMatrix mahalanobis solve_step posDef_of_pivots
  mahalanobis_eq)
open Library.Numerics.LinearAlgebra.Symmetric (Mat gain schur gain_solve optimal_risk joseph)

noncomputable section

variable {m n : ℕ}

/-! ### Recurrence facts for any symmetric matrix -/

/-- For `x` with `A x = ν` on the first `d` indices and nonzero pivots, the first `k` steps leave
the reduced equations of `x` on the indices from `k` to `d - 1`. -/
theorem reduced {A : ℕ → ℕ → ℝ} {ν x : ℕ → ℝ} {d k : ℕ} (hA : Symm A) (hk : k ≤ d)
    (hp : ∀ l < k, elimA A l l l ≠ 0) (hx : ∀ i < d, ∑ j ∈ range d, A i j * x j = ν i) :
    ∀ i, k ≤ i → i < d → ∑ j ∈ Ico k d, elimA A k i j * x j = elimR A ν k i := by
  induction k with
  | zero =>
    intro i _ hi
    rw [← range_eq_Ico]
    exact hx i hi
  | succ k ih =>
    exact solve_step hA (by omega) (hp k (by omega)) (ih (by omega) fun l hl => hp l (by omega))

theorem elimR_add (A : ℕ → ℕ → ℝ) (ν ν' : ℕ → ℝ) :
    ∀ k i, elimR A (fun i => ν i + ν' i) k i = elimR A ν k i + elimR A ν' k i
  | 0, _ => rfl
  | k + 1, i => by
    simp only [elimR]
    split_ifs
    · rw [elimR_add A ν ν' k i, elimR_add A ν ν' k k]
      ring
    · exact elimR_add A ν ν' k i

/-- A right side that vanishes on the first `k` indices is unchanged by the first `k` steps. -/
theorem elimR_lead_zero {A : ℕ → ℕ → ℝ} {ν : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, ν i = 0) :
    ∀ i, elimR A ν k i = ν i := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    have ih' := ih fun i hi => h i (by omega)
    simp only [elimR]
    split_ifs
    · rw [ih' i, ih' k, h k (by omega)]
      ring
    · exact ih' i

/-! ### The joint matrix -/

/-- The vector with `u` on the first `m` indices, `w` on the next `n`, and 0 after them. -/
def lift (u : Fin m → ℝ) (w : Fin n → ℝ) : ℕ → ℝ := fun i =>
  if hi : i < m then u ⟨i, hi⟩ else if hw : i - m < n then w ⟨i - m, hw⟩ else 0

/-- The right side `[-e; 0]`. -/
def rhs (e : Fin m → ℝ) : ℕ → ℝ := fun i => if hi : i < m then -e ⟨i, hi⟩ else 0

/-- The joint matrix `[[S, Cᵀ], [C, P]]`, with 0 outside its `m + n` indices. -/
def joint (S : Mat m m) (C : Mat n m) (P : Mat n n) : ℕ → ℕ → ℝ := fun i j =>
  if hi : i < m then
    if hj : j < m then S ⟨i, hi⟩ ⟨j, hj⟩
    else if hw : j - m < n then C ⟨j - m, hw⟩ ⟨i, hi⟩ else 0
  else if hv : i - m < n then
    if hj : j < m then C ⟨i - m, hv⟩ ⟨j, hj⟩
    else if hw : j - m < n then P ⟨i - m, hv⟩ ⟨j - m, hw⟩ else 0
  else 0

variable {S : Mat m m} {C : Mat n m} {P : Mat n n}

theorem lift_lead (u : Fin m → ℝ) (w : Fin n → ℝ) (a : Fin m) : lift u w a = u a := by
  simp [lift]

theorem lift_trail (u : Fin m → ℝ) (w : Fin n → ℝ) (a : Fin n) : lift u w (m + a) = w a := by
  simp [lift]

theorem lift_split (u : Fin m → ℝ) (w : Fin n → ℝ) :
    lift u w = fun i => lift u (0 : Fin n → ℝ) i + lift (0 : Fin m → ℝ) w i := by
  funext i
  unfold lift
  split_ifs <;> simp

theorem rhs_eq_lift (e : Fin m → ℝ) : rhs e = lift (n := n) (-e) 0 := by
  funext i
  unfold rhs lift
  split_ifs <;> simp

theorem joint_lead (a b : Fin m) : joint S C P a b = S a b := by
  simp [joint]

theorem joint_lead_trail (a : Fin m) (b : Fin n) : joint S C P a (m + b) = C b a := by
  simp [joint]

theorem joint_trail_lead (a : Fin n) (b : Fin m) : joint S C P (m + a) b = C a b := by
  simp [joint]

theorem joint_trail (a b : Fin n) : joint S C P (m + a) (m + b) = P a b := by
  simp [joint]

theorem entry_symm {k : ℕ} {A : Mat k k} (h : Aᵀ = A) (a b : Fin k) : A a b = A b a := by
  rw [← transpose_apply A b a, h]

theorem joint_symm (hS : Sᵀ = S) (hP : Pᵀ = P) : Symm (joint S C P) := by
  intro i j
  unfold joint
  split_ifs <;> first | rfl | exact entry_symm hS _ _ | exact entry_symm hP _ _

theorem toMatrix_joint : toMatrix m (joint S C P) = S := by
  ext a b
  simp [toMatrix, joint_lead]

theorem sum_joint_lead (a : Fin m) (u : Fin m → ℝ) (w : Fin n → ℝ) :
    ∑ j ∈ range (m + n), joint S C P a j * lift u w j = (S *ᵥ u + Cᵀ *ᵥ w) a := by
  rw [sum_range_add, sum_range, sum_range]
  simp [joint_lead, joint_lead_trail, lift_lead, lift_trail, mulVec, dotProduct]

theorem sum_joint_trail (a : Fin n) (u : Fin m → ℝ) (w : Fin n → ℝ) :
    ∑ j ∈ range (m + n), joint S C P (m + a) j * lift u w j = (C *ᵥ u + P *ᵥ w) a := by
  rw [sum_range_add, sum_range, sum_range]
  simp [joint_trail_lead, joint_trail, lift_lead, lift_trail, mulVec, dotProduct]

/-- After `m` nonzero pivots, the trailing rows of the joint system hold the reduced equations of
any `[u; w]`, whose right side is the joint matrix times `[u; w]`. -/
theorem trailing_solution (hS : Sᵀ = S) (hP : Pᵀ = P)
    (hp : ∀ k < m, elimA (joint S C P) k k k ≠ 0) (u : Fin m → ℝ) (w : Fin n → ℝ) (a : Fin n) :
    ∑ c : Fin n, elimA (joint S C P) m (m + a) (m + c) * w c =
      elimR (joint S C P) (lift (S *ᵥ u + Cᵀ *ᵥ w) (C *ᵥ u + P *ᵥ w)) m (m + a) := by
  have hx : ∀ i < m + n, ∑ j ∈ range (m + n), joint S C P i j * lift u w j =
      lift (S *ᵥ u + Cᵀ *ᵥ w) (C *ᵥ u + P *ᵥ w) i := by
    intro i hi
    by_cases hm : i < m
    · obtain ⟨a', rfl⟩ : ∃ a' : Fin m, i = a' := ⟨⟨i, hm⟩, rfl⟩
      rw [lift_lead]
      exact sum_joint_lead a' u w
    · obtain ⟨c, rfl⟩ : ∃ c, i = m + c := ⟨i - m, by omega⟩
      have := sum_joint_trail (S := S) (C := C) (P := P) ⟨c, by omega⟩ u w
      rw [lift_trail (u := S *ᵥ u + Cᵀ *ᵥ w) (C *ᵥ u + P *ᵥ w) ⟨c, by omega⟩]
      exact this
  have h := reduced (joint_symm hS hP) (Nat.le_add_right m n) hp hx (m + a) (by omega)
    (by omega)
  rw [← h, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range]
  simp [lift_trail]

/-! ### The update -/

theorem gain_unique {S : Mat m m} {C : Mat n m} {K : Mat n m} (hu : IsUnit S.det)
    (hK : K * S = C) : K = gain C S := by
  rw [gain, ← hK, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Three-pivot form for `m` observations: after `m` positive pivots of the joint matrix of
symmetric `S` and `P`, `S` is positive definite, the gain solves `K S = C`, the accumulated
distance is `eᵀ S⁻¹ e`, the trailing right side is `K e`, and the trailing block is
`P - K Cᵀ`. -/
theorem pivots_update (hS : Sᵀ = S) (hP : Pᵀ = P)
    (hp : ∀ k < m, 0 < elimA (joint S C P) k k k) (e : Fin m → ℝ) :
    S.PosDef ∧ gain C S * S = C ∧
      quad (joint S C P) (rhs e) m = mahalanobis S e ∧
      (∀ i : Fin n, elimR (joint S C P) (rhs e) m (m + i) = (gain C S *ᵥ e) i) ∧
      ∀ i j : Fin n, elimA (joint S C P) m (m + i) (m + j) = schur P C S i j := by
  have hsym := joint_symm (C := C) hS hP
  have hpd : S.PosDef := by
    have h := posDef_of_pivots hsym hp
    rwa [toMatrix_joint] at h
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hp' : ∀ k < m, elimA (joint S C P) k k k ≠ 0 := fun k hk => (hp k hk).ne'
  set K := gain C S with hKdef
  have hK : K * S = C := gain_solve C hu
  have hSK : S * Kᵀ = Cᵀ := by rw [← hS, ← transpose_mul, hK]
  have hCK : C * Kᵀ = K * Cᵀ := by rw [← hSK, ← Matrix.mul_assoc, hK]
  refine ⟨hpd, hK, ?_, fun a => ?_, fun a b => ?_⟩
  · rw [← mahalanobis_eq hsym hp, toMatrix_joint]
    have : (fun i : Fin m => rhs e i) = -e := by
      funext i
      simp [rhs]
    rw [this]
    simp [mahalanobis, mulVec_neg]
  · have h := trailing_solution (C := C) hS hP hp' (-(S⁻¹ *ᵥ e)) 0 a
    have h1 : S *ᵥ -(S⁻¹ *ᵥ e) + Cᵀ *ᵥ 0 = -e := by
      rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, mulVec_zero, add_zero]
    have h2 : C *ᵥ -(S⁻¹ *ᵥ e) + P *ᵥ 0 = -(K *ᵥ e) := by
      rw [mulVec_neg, mulVec_mulVec, mulVec_zero, add_zero, hKdef, gain]
    rw [h1, h2, lift_split, elimR_add, ← rhs_eq_lift,
      elimR_lead_zero (ν := lift (0 : Fin m → ℝ) (-(K *ᵥ e))) (fun i hi => by simp [lift, hi]),
      lift_trail] at h
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h
    rw [Pi.neg_apply] at h
    linarith
  · have h := trailing_solution (C := C) hS hP hp' (-(Kᵀ *ᵥ Pi.single b 1)) (Pi.single b 1) a
    have h1 : S *ᵥ -(Kᵀ *ᵥ Pi.single b 1) + Cᵀ *ᵥ Pi.single b 1 = 0 := by
      rw [mulVec_neg, mulVec_mulVec, hSK, neg_add_cancel]
    have h2 : C *ᵥ -(Kᵀ *ᵥ Pi.single b 1) + P *ᵥ Pi.single b 1 =
        schur P C S *ᵥ Pi.single b 1 := by
      rw [mulVec_neg, mulVec_mulVec, hCK, schur, sub_mulVec, ← hKdef]
      abel
    rw [h1, h2, elimR_lead_zero (fun i hi => by simp [lift, hi]), lift_trail,
      mulVec_single_one] at h
    simpa [Pi.single_apply] using h

/-! ### Observations `S = H P Hᵀ + V` and `C = P Hᵀ` -/

/-- The trailing block equals the Joseph form at the gain, for any `V`. -/
theorem schur_joseph (H : Mat m n) (P : Mat n n) (V : Mat m m) (hP : Pᵀ = P)
    (hu : IsUnit (H * (P * Hᵀ) + V).det) :
    schur P (P * Hᵀ) (H * (P * Hᵀ) + V) =
      (1 - gain (P * Hᵀ) (H * (P * Hᵀ) + V) * H) * P *
          (1 - gain (P * Hᵀ) (H * (P * Hᵀ) + V) * H)ᵀ +
        gain (P * Hᵀ) (H * (P * Hᵀ) + V) * V * (gain (P * Hᵀ) (H * (P * Hᵀ) + V))ᵀ := by
  rw [← optimal_risk _ _ hu, ← Matrix.mul_assoc H P Hᵀ]
  exact joseph P H V _ hP

/-- For a symmetric prior and noise with nonnegative quadratic forms and an invertible `S`, the
trailing block has a nonnegative quadratic form. -/
theorem schur_nonneg (H : Mat m n) (P : Mat n n) (V : Mat m m) (hP : Pᵀ = P)
    (hP0 : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x)) (hV0 : ∀ y, 0 ≤ y ⬝ᵥ (V *ᵥ y))
    (hu : IsUnit (H * (P * Hᵀ) + V).det) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (schur P (P * Hᵀ) (H * (P * Hᵀ) + V) *ᵥ x) := by
  have hb : ∀ {k : ℕ} {A : Mat k k}, (∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) →
      Library.Numerics.LinearAlgebra.Symmetric.Below 0 A := fun h x => by
    simpa using h x
  have hi : IsUnit (Demos.Navigation.Model.innovation P H V).det := by
    rwa [Demos.Navigation.Model.innovation, Matrix.mul_assoc]
  have h := Demos.Navigation.Model.posterior_nonnegative H (hb hP0) (hb hV0) hP hi x
  simpa [Demos.Navigation.Model.update, Demos.Navigation.Model.innovation, Matrix.mul_assoc]
    using h

end

end Imu.Elimination
