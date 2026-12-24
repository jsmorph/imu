module

public import Imu.VelocityProof

@[expose] public section

/-! Positive definiteness of the exact pre-reset posterior.

The Joseph form `(I - K H) P (I - K H)ᵀ + K V Kᵀ` is positive definite for positive definite `P`
and `V` and any `H` and `K`: at a nonzero `x` both terms are nonnegative, and both vanish only if
`(I - K H)ᵀ x = 0` and `Kᵀ x = 0`, which contradicts `(I - K H)ᵀ x + Hᵀ (Kᵀ x) = x`.  A result
that `Imu.Result.spec` describes has status 0 only after both covariance checks, which give
positive definite real matrices of the prior and the noise, and its exact posterior then equals
the Joseph form.

These theorems concern the exact posterior `Imu.posterior` of the real values of the arguments,
which the returned pairs `lower[k]`, `upper[k]` enclose entry by entry.  They state nothing about
the matrix of the lower ends, the matrix of the upper ends, or a matrix of rounded midpoints,
each of which can be indefinite. -/

namespace Imu
open Geometry Observation Matrix
open Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (realOf)

/-- `xᵀ (M A Mᵀ) x` is the quadratic form of `A` at `Mᵀ x`. -/
theorem quad_congr {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ ((M * A * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- The Joseph form of positive definite `P` and `V` is positive definite for every `H` and
`K`. -/
theorem joseph_posDef {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (H : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ) (hP : P.PosDef)
    (hV : V.PosDef) :
    ((1 - K * H) * P * (1 - K * H)ᵀ + K * V * Kᵀ).PosDef := by
  have sP : Pᵀ = P := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have sV : Vᵀ = V := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_mul, transpose_transpose, sP, transpose_mul, transpose_mul, transpose_transpose,
      sV, Matrix.mul_assoc, Matrix.mul_assoc]
  · set y := (1 - K * H)ᵀ *ᵥ x
    set w := Kᵀ *ᵥ x
    have qP : ∀ u, 0 ≤ u ⬝ᵥ (P *ᵥ u) := fun u => by
      simpa using hP.posSemidef.dotProduct_mulVec_nonneg u
    have qV : ∀ u, 0 ≤ u ⬝ᵥ (V *ᵥ u) := fun u => by
      simpa using hV.posSemidef.dotProduct_mulVec_nonneg u
    have split : x = y + Hᵀ *ᵥ w := by
      simp only [y, w, transpose_sub, transpose_one, transpose_mul, sub_mulVec, one_mulVec,
        mulVec_mulVec]
      abel
    have form : star x ⬝ᵥ (((1 - K * H) * P * (1 - K * H)ᵀ + K * V * Kᵀ) *ᵥ x) =
        y ⬝ᵥ (P *ᵥ y) + w ⬝ᵥ (V *ᵥ w) := by
      rw [star_trivial, add_mulVec, dotProduct_add, quad_congr, quad_congr]
    rw [form]
    by_cases hy : y = 0
    · have hw : w ≠ 0 := fun hw => hx (by rw [split, hy, hw, mulVec_zero, add_zero])
      have := hV.dotProduct_mulVec_pos hw
      rw [star_trivial] at this
      linarith [qP y]
    · have := hP.dotProduct_mulVec_pos hy
      rw [star_trivial] at this
      linarith [qV w]

/-- The exact pre-reset posterior `P - K Cᵀ` of the real values of the arguments, with the
matrices of `Imu.Result.update`. -/
noncomputable def posterior (R g b r prior noise : Array Float) : Covariance :=
  let H := design (mat 3 3 R) (vec g) (vec b) (vec r)
  let P := mat 15 15 prior
  let V := mat 3 3 noise
  let C := P * Hᵀ
  let S := H * C + V
  let K := gain C S
  P - K * Cᵀ

/-- A result with status 0 that `Result.spec` describes has a positive definite exact
pre-reset posterior, whatever its verdict. -/
theorem spec_posterior_posDef {out : Result} {v R g b r z prior noise : Array Float}
    {threshold : Float} (h : out.spec v R g b r z prior noise threshold)
    (ok : out.status = 0) : (posterior R g b r prior noise).PosDef := by
  unfold Result.spec at h
  rw [ite_eq_left ok] at h
  obtain ⟨-, -, -, pdP, pdV, upd⟩ := h
  obtain ⟨-, -, -, joseph_eq, -⟩ := upd
  change posterior R g b r prior noise = _ at joseph_eq
  rw [joseph_eq]
  exact joseph_posDef _ _ pdP pdV

/-- An accepted result, verdict 1, that `Result.spec` describes has status 0, a positive
definite exact posterior whose entry `(i, j)` lies between the returned `lower` and `upper`
values at index `18 + 15 i + j`, and a positive upper value at each diagonal index. -/
theorem spec_accepted_posterior {out : Result} {v R g b r z prior noise : Array Float}
    {threshold : Float} (h : out.spec v R g b r z prior noise threshold)
    (acc : out.verdict = 1) :
    out.status = 0 ∧ (posterior R g b r prior noise).PosDef ∧
      (∀ i j : Fin 15,
        out.bounds (18 + (15 * i.val + j.val)) (posterior R g b r prior noise i j)) ∧
      ∀ i : Fin 15, 0 < realOf out.upper[18 + (15 * i.val + i.val)]! := by
  have ok : out.status = 0 := by
    by_contra hs
    have h' := h
    unfold Result.spec at h'
    rw [ite_eq_right hs] at h'
    rw [h'.1] at acc
    exact absurd acc (by decide)
  have pd := spec_posterior_posDef h ok
  unfold Result.spec at h
  rw [ite_eq_left ok] at h
  obtain ⟨-, -, -, -, -, upd⟩ := h
  obtain ⟨-, -, -, -, -, -, est⟩ := upd
  have cov : ∀ i j : Fin 15,
      out.bounds (18 + (15 * i.val + j.val)) (posterior R g b r prior noise i j) := by
    rcases est with ⟨-, -, -, e⟩ | ⟨v2, -⟩ | ⟨v0, -⟩
    · exact e.2.2.2.2
    · rw [v2] at acc; exact absurd acc (by decide)
    · rw [v0] at acc; exact absurd acc (by decide)
  refine ⟨ok, pd, cov, fun i => ?_⟩
  have diag : 0 < posterior R g b r prior noise i i := by
    have := pd.dotProduct_mulVec_pos (x := Pi.single i 1) (by simp)
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  exact diag.trans_le (cov i i).2.2.2.2

end Imu
