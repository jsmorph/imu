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

theorem design_zero_arm (R : Mat3) (g b : Vec3) :
    design R g b 0 = Update.velocityH := by
  ext i j
  by_cases he : j.val = i.val + 3
  · simp [design, Update.velocityH, he]
  · simp [design, Update.velocityH, he, attitudeBlock, biasBlock]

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
  obtain ⟨pd, gain_eq, dist, dx, post, joseph_eq⟩ :=
    Update.solve_observation (H := H) hs hc pp he hp hv (finish_status ok)
  change S.PosDef at pd
  have kj : K * S = C := gain_eq
  have sk : S * Kᵀ = Cᵀ := by rw [← sym, ← transpose_mul, kj]
  have ps : (P - K * Cᵀ)ᵀ = P - K * Cᵀ := by
    rw [transpose_sub, hp, transpose_mul, transpose_transpose, ← sk, ← Matrix.mul_assoc, kj]
  have hn : 0 ≤ mahalanobis S ε := by
    simpa [mahalanobis] using pd.inv.posSemidef.dotProduct_mulVec_nonneg ε
  refine ⟨pd, gain_eq, ps, joseph_eq, ?_,
    finish_sound ft dist hn dx post ps ok⟩
  intro hp0 hv0
  exact Update.update_nonneg (H := H) hp
    (fun x => by simpa using hp0.dotProduct_mulVec_nonneg x)
    (fun x => by simpa using hv0.dotProduct_mulVec_nonneg x) pd

end Imu
