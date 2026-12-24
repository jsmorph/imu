module

public import Imu.Correction
public import Imu.ReadoutProof
public import Imu.Update

@[expose] public section

namespace Imu
open Geometry Observation Matrix
open Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (realOf)
open Demos.Gate.Model (mahalanobis)
open CodeLib.IEEE64 (Finite)

/-- Exact update of the real values of the binary64 arguments, before attitude reset. -/
def Result.update (out : Result) (v R g b r z prior noise : Array Float) (threshold : Float) :=
  let H := design (mat 3 3 R) (vec g) (vec b) (vec r)
  let ε := innovation (vec z) (vec v) (mat 3 3 R) (vec g) (vec b) (vec r)
  let P := mat 15 15 prior
  let V := mat 3 3 noise
  let C := P * Hᵀ
  let S := H * C + V
  let K := gain C S
  let A := 1 - K * H
  let P' := P - K * Cᵀ
  S.PosDef ∧ K * S = C ∧ P'ᵀ = P' ∧ P' = A * P * Aᵀ + K * V * Kᵀ ∧
  (P.PosSemidef → V.PosSemidef → ∀ x, 0 ≤ x ⬝ᵥ (P' *ᵥ x)) ∧
  out.checked (realOf threshold) (mahalanobis S ε) (vec v) (K *ᵥ ε) P'

theorem correct_sound {v R g b r z prior noise : Array Float} {threshold : Float}
    (ft : Finite threshold.toBits)
    (hp : (mat 15 15 prior)ᵀ = mat 15 15 prior) (hv : (mat 3 3 noise)ᵀ = mat 3 3 noise)
    (ok : (correct v R g b r z prior noise threshold).status = 0) :
    (correct v R g b r z prior noise threshold).update v R g b r z prior noise threshold := by
  have hr := points_vec r
  have hw := spin_covers g b hr
  have he := residual_covers z v R hw
  have hh := jacobian_covers R hw hr
  have pp := points_prior prior
  have hc := cross_covers pp hh
  have hs := innovationCov_covers hh hc noise
  let H := design (mat 3 3 R) (vec g) (vec b) (vec r)
  let ε := innovation (vec z) (vec v) (mat 3 3 R) (vec g) (vec b) (vec r)
  let P := mat 15 15 prior
  let V := mat 3 3 noise
  let C := P * Hᵀ
  let S := H * C + V
  let K := gain C S
  have sym : Sᵀ = S := Update.innovCov_symm hp hv
  unfold correct at ok ⊢
  simp only at ok ⊢
  obtain ⟨pd, gain_eq, dist, dx, post⟩ := Update.solve_sound hs hc pp he sym hp (finish_status ok)
  have unit : IsUnit S.det := isUnit_iff_ne_zero.mpr pd.det_pos.ne'
  have kj : K * S = C := gain_eq
  have sk : S * Kᵀ = Cᵀ := by rw [← sym, ← transpose_mul, kj]
  have ps : (P - K * Cᵀ)ᵀ = P - K * Cᵀ := by
    rw [transpose_sub, hp, transpose_mul, transpose_transpose, ← sk, ← Matrix.mul_assoc, kj]
  have hn : 0 ≤ mahalanobis S ε := by
    simpa [mahalanobis] using pd.inv.posSemidef.dotProduct_mulVec_nonneg ε
  refine ⟨pd, gain_eq, ps, Elimination.schur_joseph H P V hp unit, ?_,
    finish_sound ft dist hn dx post ps ok⟩
  intro hp0 hv0
  exact Elimination.schur_nonneg H P V hp
    (fun x => by simpa using hp0.dotProduct_mulVec_nonneg x)
    (fun x => by simpa using hv0.dotProduct_mulVec_nonneg x) unit

end Imu
