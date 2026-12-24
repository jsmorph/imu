module

public import Imu.Posterior

@[expose] public section

/-! A stored covariance that dominates the exact posterior.

A symmetric matrix `M`, such as rounded midpoints, approximates a symmetric exact matrix `P`
with `|P i j - M i j| ≤ s i * s j * E i j` for positive scales `s`.  A matrix `B` with the
off-diagonal entries of `M` and diagonal entries at least `M i i + s i ^ 2 * ∑ j, E i j` then
has `B - P` positive semidefinite, so `B` is positive definite when `P` is.  At each pair of
indices, `2 |d x y| ≤ e₁ (s x)² + e₂ (t y)²` for `|d| ≤ s t e₁` and `|d| ≤ s t e₂`, and the
right sides summed over all pairs give the quadratic form of the diagonal increase.  The bounds `E` need no symmetry and no sign
condition, since the symmetry of `P` and `M` gives the bound at `(i, j)` from both `E i j` and
`E j i`, and positive scales make every `E i j` nonnegative.

The hypotheses concern real numbers.  A program that computes `M`, `E`, `s`, and `B` in
binary64 must establish them for the real values of the words it uses, with the same scales in
the bounds and in the diagonal increase.  `realOf` gives non-finite words real values,
`2 ^ 1024` for `+∞`, so the hypotheses can hold for a stored array with an infinite diagonal
entry, which the next call's input check rejects. -/

namespace Imu.RowBound
open Geometry Observation Matrix Finset
open Library.Numerics.Filters.Kalman (realOf)

theorem pair {d e₁ e₂ s t x y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h₁ : |d| ≤ s * t * e₁) (h₂ : |d| ≤ s * t * e₂) :
    d * x * y ≤ (e₁ * (s * x) ^ 2 + e₂ * (t * y) ^ 2) / 2 := by
  have key : ∀ e, |d| ≤ s * t * e → d * x * y ≤ e * ((s * x) ^ 2 + (t * y) ^ 2) / 2 := by
    intro e he
    have h₃ := mul_nonneg (by linarith [le_abs_self d] : 0 ≤ s * t * e - d)
      (sq_nonneg (s * x + t * y))
    have h₄ := mul_nonneg (by linarith [neg_abs_le d] : 0 ≤ s * t * e + d)
      (sq_nonneg (s * x - t * y))
    have h₅ : 0 ≤ s * t * (2 * e * ((s * x) ^ 2 + (t * y) ^ 2) - 4 * (d * x * y)) := by
      have : s * t * (2 * e * ((s * x) ^ 2 + (t * y) ^ 2) - 4 * (d * x * y)) =
          (s * t * e - d) * (s * x + t * y) ^ 2 + (s * t * e + d) * (s * x - t * y) ^ 2 := by
        ring
      rw [this]
      exact add_nonneg h₃ h₄
    have := (mul_nonneg_iff_of_pos_left (mul_pos hs ht)).mp h₅
    linarith
  rcases le_total e₁ e₂ with h | h
  · have := key e₁ h₁
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (t * y))]
  · have := key e₂ h₂
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (s * x))]

/-- The quadratic form of a symmetric `D` with scaled entrywise bounds `E` lies below the form
of the diagonal of scaled row sums. -/
theorem form_le {n : ℕ} {D E : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hD : Dᵀ = D) (hE : ∀ i j, |D i j| ≤ s i * s j * E i j) (x : Fin n → ℝ) :
    x ⬝ᵥ (D *ᵥ x) ≤ ∑ i, (∑ j, E i j) * (s i * x i) ^ 2 := by
  have one (i j : Fin n) :
      x i * (D i j * x j) ≤ (E i j * (s i * x i) ^ 2 + E j i * (s j * x j) ^ 2) / 2 := by
    have h₂ : |D i j| ≤ s i * s j * E j i := by
      rw [show D i j = D j i by rw [← transpose_apply D j i, hD], mul_comm (s i)]
      exact hE j i
    have := pair (x := x i) (y := x j) (hs i) (hs j) (hE i j) h₂
    linarith
  calc x ⬝ᵥ (D *ᵥ x) = ∑ i, ∑ j, x i * (D i j * x j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (E i j * (s i * x i) ^ 2 + E j i * (s j * x j) ^ 2) / 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => one i j
    _ = ∑ i, (∑ j, E i j) * (s i * x i) ^ 2 := by
        simp only [add_div, sum_add_distrib]
        rw [sum_comm (f := fun i j => E j i * (s j * x j) ^ 2 / 2)]
        simp only [← sum_div, ← sum_mul]
        ring

/-- The scaled row bound: `B - P` is positive semidefinite. -/
theorem sub_posSemidef {n : ℕ} {P M B E : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hP : Pᵀ = P) (hM : Mᵀ = M) (hs : ∀ i, 0 < s i)
    (hE : ∀ i j, |P i j - M i j| ≤ s i * s j * E i j)
    (hoff : ∀ i j, i ≠ j → B i j = M i j)
    (hdiag : ∀ i, M i i + s i ^ 2 * ∑ j, E i j ≤ B i i) :
    (B - P).PosSemidef := by
  set δ : Fin n → ℝ := fun i => B i i - M i i
  have hB : B = M + diagonal δ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [δ]
    · simp [diagonal_apply_ne _ h, hoff i j h]
  have hD : (P - M)ᵀ = P - M := by rw [transpose_sub, hP, hM]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, hP, hB,
      transpose_add, hM, diagonal_transpose]
  · have h := form_le (E := E) hs hD (fun i j => by exact hE i j) x
    have split : B - P = diagonal δ - (P - M) := by rw [hB]; abel
    have diag : x ⬝ᵥ (diagonal δ *ᵥ x) = ∑ i, δ i * x i ^ 2 := by
      simp only [dotProduct, mulVec_diagonal]
      exact sum_congr rfl fun i _ => by ring
    have gap : ∑ i, (∑ j, E i j) * (s i * x i) ^ 2 ≤ ∑ i, δ i * x i ^ 2 :=
      sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i))
        simp only [δ]
        nlinarith
    rw [star_trivial, split, sub_mulVec, dotProduct_sub, diag]
    linarith

/-- The scaled row bound: `B` is positive definite when `P` is. -/
theorem posDef {n : ℕ} {P M B E : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hP : P.PosDef) (hM : Mᵀ = M) (hs : ∀ i, 0 < s i)
    (hE : ∀ i j, |P i j - M i j| ≤ s i * s j * E i j)
    (hoff : ∀ i j, i ≠ j → B i j = M i j)
    (hdiag : ∀ i, M i i + s i ^ 2 * ∑ j, E i j ≤ B i i) :
    B.PosDef := by
  have sP : Pᵀ = P := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have h := hP.add_posSemidef (sub_posSemidef sP hM hs hE hoff hdiag)
  rwa [add_sub_cancel] at h

/-- The scaled row bound from endpoints `lo ≤ P ≤ hi`, with the row terms bounding the
deviation of each endpoint from `M`. -/
theorem of_endpoints {n : ℕ} {P M B E lo hi : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hP : Pᵀ = P) (hM : Mᵀ = M) (hs : ∀ i, 0 < s i)
    (hlo : ∀ i j, lo i j ≤ P i j) (hhi : ∀ i j, P i j ≤ hi i j)
    (dlo : ∀ i j, M i j - lo i j ≤ s i * s j * E i j)
    (dhi : ∀ i j, hi i j - M i j ≤ s i * s j * E i j)
    (hoff : ∀ i j, i ≠ j → B i j = M i j)
    (hdiag : ∀ i, M i i + s i ^ 2 * ∑ j, E i j ≤ B i i) :
    (B - P).PosSemidef ∧ (P.PosDef → B.PosDef) := by
  have hE : ∀ i j, |P i j - M i j| ≤ s i * s j * E i j := fun i j =>
    abs_le.mpr ⟨by linarith [hlo i j, dlo i j], by linarith [hhi i j, dhi i j]⟩
  exact ⟨sub_posSemidef hP hM hs hE hoff hdiag, fun pd => posDef pd hM hs hE hoff hdiag⟩

/-- A stored matrix `next` from an accepted velocity update.  Its off-diagonal real values are
those of a symmetric matrix `mid`, the row terms bound the deviations of the returned lower and
upper values from `mid`, and its diagonal values are at least those of `mid` plus the scaled
row sums.  Then `next` dominates the exact pre-reset posterior and is positive definite. -/
theorem accepted {out : Result} {v R g b r z prior noise : Array Float} {threshold : Float}
    (h : out.spec v R g b r z prior noise threshold) (acc : out.verdict = 1)
    {mid next : Array Float} {s : Fin 15 → ℝ} {E : Matrix (Fin 15) (Fin 15) ℝ}
    (hM : (mat 15 15 mid)ᵀ = mat 15 15 mid) (hs : ∀ i, 0 < s i)
    (dlo : ∀ i j : Fin 15,
      mat 15 15 mid i j - realOf out.lower[18 + (15 * i.val + j.val)]! ≤ s i * s j * E i j)
    (dhi : ∀ i j : Fin 15,
      realOf out.upper[18 + (15 * i.val + j.val)]! - mat 15 15 mid i j ≤ s i * s j * E i j)
    (hoff : ∀ i j : Fin 15, i ≠ j → mat 15 15 next i j = mat 15 15 mid i j)
    (hdiag : ∀ i : Fin 15, mat 15 15 mid i i + s i ^ 2 * ∑ j, E i j ≤ mat 15 15 next i i) :
    (mat 15 15 next - posterior R g b r prior noise).PosSemidef ∧ (mat 15 15 next).PosDef := by
  obtain ⟨-, pd, cov, -⟩ := spec_accepted_posterior h acc
  have sP : (posterior R g b r prior noise)ᵀ = posterior R g b r prior noise := by
    simpa [conjTranspose_eq_transpose_of_trivial] using pd.isHermitian.eq
  have ⟨psd, pos⟩ := of_endpoints (B := mat 15 15 next) (E := E)
    (lo := fun i j => realOf out.lower[18 + (15 * i.val + j.val)]!)
    (hi := fun i j => realOf out.upper[18 + (15 * i.val + j.val)]!)
    sP hM hs (fun i j => (cov i j).2.2.2.1) (fun i j => (cov i j).2.2.2.2) dlo dhi hoff hdiag
  exact ⟨psd, pos pd⟩

end Imu.RowBound
