module

public import Imu.Posterior

@[expose] public section

/-! The excess covariance of a suboptimal gain.

For symmetric `P` and `V`, `C = P Hᵀ`, `S = H C + V`, and any `K` with `K S = C`, the Joseph
covariance `J(L) = (I - L H) P (I - L H)ᵀ + L V Lᵀ` of an arbitrary gain `L` satisfies
`J(L) - J(K) = (L - K) S (L - K)ᵀ` and `J(K) = P - K Cᵀ`.  Neither equation needs an inverse
of `S`.  The difference is positive semidefinite when `S` is.

These are equations between exact real matrices.  They state nothing about a binary64
computation of `J(L)` for a representable gain `L`, whose rounding needs its own enclosure. -/

namespace Imu.Excess
open Geometry Observation Matrix
open Library.Numerics.LinearAlgebra.Symmetric (gain risk joseph)

/-- The error matrix `P - L Cᵀ - C Lᵀ + L S Lᵀ` of a gain `L` exceeds that of a solution of
`K S = C` by `(L - K) S (L - K)ᵀ`. -/
theorem risk_excess {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin n) (Fin m) ℝ} (hS : Sᵀ = S)
    (hK : K * S = C) (L : Matrix (Fin n) (Fin m) ℝ) :
    risk P C S L - risk P C S K = (L - K) * S * (L - K)ᵀ := by
  subst hK
  simp only [risk, transpose_mul, hS, transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]
  abel

theorem risk_optimal {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin n) (Fin m) ℝ} (hK : K * S = C) :
    risk P C S K = P - K * Cᵀ := by
  rw [risk, hK]
  abel

theorem joseph_risk {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hP : Pᵀ = P) (hC : C = P * Hᵀ) (hS : S = H * C + V) (L : Matrix (Fin n) (Fin m) ℝ) :
    (1 - L * H) * P * (1 - L * H)ᵀ + L * V * Lᵀ = risk P C S L := by
  rw [hS, hC, ← Matrix.mul_assoc, joseph P H V L hP]

theorem innovation_symm {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hP : Pᵀ = P) (hV : Vᵀ = V) (hC : C = P * Hᵀ) (hS : S = H * C + V) : Sᵀ = S := by
  rw [hS, hC, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP, hV,
    Matrix.mul_assoc]

/-- The excess covariance identity `J(L) - J(K) = (L - K) S (L - K)ᵀ`. -/
theorem joseph_excess {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    {K : Matrix (Fin n) (Fin m) ℝ} (hP : Pᵀ = P) (hV : Vᵀ = V) (hC : C = P * Hᵀ)
    (hS : S = H * C + V) (hK : K * S = C) (L : Matrix (Fin n) (Fin m) ℝ) :
    (1 - L * H) * P * (1 - L * H)ᵀ + L * V * Lᵀ -
        ((1 - K * H) * P * (1 - K * H)ᵀ + K * V * Kᵀ) = (L - K) * S * (L - K)ᵀ := by
  rw [joseph_risk hP hC hS, joseph_risk hP hC hS]
  exact risk_excess (innovation_symm hP hV hC hS) hK L

/-- The Joseph covariance of a solution of `K S = C` is `P - K Cᵀ`. -/
theorem joseph_optimal {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    {K : Matrix (Fin n) (Fin m) ℝ} (hP : Pᵀ = P) (hC : C = P * Hᵀ) (hS : S = H * C + V)
    (hK : K * S = C) :
    (1 - K * H) * P * (1 - K * H)ᵀ + K * V * Kᵀ = P - K * Cᵀ := by
  rw [joseph_risk hP hC hS, risk_optimal hK]

/-- The Joseph covariance of any gain is the optimal covariance `P - K Cᵀ` plus the excess,
and the excess is positive semidefinite when `S` is. -/
theorem joseph_split {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    {K : Matrix (Fin n) (Fin m) ℝ} (hP : Pᵀ = P) (hV : Vᵀ = V) (hC : C = P * Hᵀ)
    (hS : S = H * C + V) (hK : K * S = C) (L : Matrix (Fin n) (Fin m) ℝ) :
    (1 - L * H) * P * (1 - L * H)ᵀ + L * V * Lᵀ = P - K * Cᵀ + (L - K) * S * (L - K)ᵀ ∧
      (S.PosSemidef →
        ((1 - L * H) * P * (1 - L * H)ᵀ + L * V * Lᵀ - (P - K * Cᵀ)).PosSemidef) := by
  have e := joseph_excess hP hV hC hS hK L
  rw [joseph_optimal hP hC hS hK] at e
  refine ⟨by rw [← e]; abel, fun pS => ?_⟩
  rw [e, ← conjTranspose_eq_transpose_of_trivial]
  exact pS.mul_mul_conjTranspose_same _

/-- For a velocity update with status 0, the Joseph covariance of any 15 by 3 gain `L` is the
exact pre-reset posterior, which an accepted result encloses entry by entry, plus the
positive semidefinite excess `(L - K) S (L - K)ᵀ`. -/
theorem accepted {out : Result} {v R g b r z prior noise : Array Float} {threshold : Float}
    (h : out.spec v R g b r z prior noise threshold) (ok : out.status = 0)
    (L : Matrix (Fin 15) (Fin 3) ℝ) :
    let H := design (mat 3 3 R) (vec g) (vec b) (vec r)
    let P := mat 15 15 prior
    let V := mat 3 3 noise
    let C := P * Hᵀ
    let S := H * C + V
    let K := gain C S
    (1 - L * H) * P * (1 - L * H)ᵀ + L * V * Lᵀ =
        posterior R g b r prior noise + (L - K) * S * (L - K)ᵀ ∧
      ((1 - L * H) * P * (1 - L * H)ᵀ + L * V * Lᵀ - posterior R g b r prior noise).PosSemidef := by
  intro H P V C S K
  unfold Result.spec at h
  rw [ite_eq_left ok] at h
  obtain ⟨-, -, -, pdP, pdV, upd⟩ := h
  obtain ⟨pdS, hK, -⟩ := upd
  have sP : Pᵀ = P := by
    simpa [conjTranspose_eq_transpose_of_trivial] using pdP.isHermitian.eq
  have sV : Vᵀ = V := by
    simpa [conjTranspose_eq_transpose_of_trivial] using pdV.isHermitian.eq
  exact joseph_split (C := C) (S := S) sP sV rfl rfl hK L |>.imp id (· pdS.posSemidef)

end Imu.Excess
