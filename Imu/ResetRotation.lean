module

public import Imu.Reset

@[expose] public section

/-! The reset differential for rotation matrices.

`rot q` is the matrix of `x ↦ q x q̄` for a quaternion `q`, and `rot (p q) = rot p * rot q`.
Rodrigues' formula `Exp(d) = I + (sin α/α) D + ((1 - cos α)/α²) D²` equals `rot (q d)` for the
unit quaternion of `Imu.Reset`, so `Exp(-d) Exp(d + ε h) = rot (q(-d) q(d + ε h))`.  The product
equals `I` at `ε = 0`, and for every `d` and `h` its derivative there is `[Jr(d) h]ₓ`: the
derivative of `rot (p ε) x = p ε x (p ε)‾` is `P' x - x P'` for a derivative `P'` of the
quaternions with zero real part, since `p ε (p ε)‾ = 1` for every `ε`, and that commutator is
twice the cross product of the vector part of `P'` with `x`.

These statements involve rotation matrices alone.  A logarithm of rotation matrices that inverts
`Exp` near `I` and has derivative `[w]ₓ ↦ w` at `I` therefore gives `Log(Exp(-d) Exp(d + ε h))`
the derivative `Jr(d) h` at `ε = 0`; such a logarithm is not defined here.  The theorems concern
exact real functions. -/

namespace Imu.Reset
open Matrix Real Quaternion
open Imu.Geometry

/-- Rodrigues' formula `Exp(d) = I + (sin α/α) D + ((1 - cos α)/α²) D²` with `D = [d]ₓ`. -/
noncomputable def expSO3 (d : Vec3) : Mat3 :=
  1 + (sin (angle d) / angle d) • skew d + ((1 - cos (angle d)) / angle d ^ 2) • (skew d * skew d)

/-- The matrix of `x ↦ q x q̄` for a quaternion `q = (w, x, y, z)`, which `rot_mulVec` states. -/
def rot (q : ℍ[ℝ]) : Mat3 :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

/-- `rot` is multiplicative for all quaternions. -/
theorem rot_mulVec (q : ℍ[ℝ]) (x : Vec3) : rot q *ᵥ x = vecPart (q * ofVec x * star q) := by
  ext i; fin_cases i <;> simp [rot, vecPart, ofVec, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem rot_mul (p q : ℍ[ℝ]) : rot (p * q) = rot p * rot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The unit quaternion `q(d)` represents the rotation `Exp(d)`. -/
theorem rot_quat (d : Vec3) : rot (quat d) = expSO3 d := by
  by_cases hd : d = 0
  · subst hd; rw [quat_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot, expSO3, angle]
  have ha := angle_ne hd
  have hsq := angle_sq d
  rw [dot_fin3] at hsq
  have hpy := sin_sq_add_cos_sq (angle d / 2)
  have hs2 : sin (angle d) = 2 * sin (angle d / 2) * cos (angle d / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hc2 : cos (angle d) = 1 - 2 * sin (angle d / 2) ^ 2 := by
    have := Real.cos_two_mul (angle d / 2)
    rw [show 2 * (angle d / 2) = angle d by ring] at this
    linarith
  rw [expSO3, hs2, hc2, quat]
  generalize sin (angle d / 2) = s at *
  generalize cos (angle d / 2) = c at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, skew] <;>
    field_simp <;>
    first
    | ring1
    | linear_combination (angle d ^ 2) * hpy - s ^ 2 * hsq

theorem expSO3_mul (d e : Vec3) : expSO3 d * expSO3 e = rot (quat d * quat e) := by
  rw [rot_mul, rot_quat, rot_quat]

/-- The conjugate as a linear expression, used for its derivative. -/
theorem star_eq (q : ℍ[ℝ]) : star q = (2 * q.re) • (1 : ℍ[ℝ]) - q := by
  ext <;> simp; ring

noncomputable def reL : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))

theorem hasDerivAt_star {p : ℝ → ℍ[ℝ]} {P : ℍ[ℝ]} (hp : HasDerivAt p P 0) :
    HasDerivAt (fun ε => star (p ε)) ((2 * P.re) • (1 : ℍ[ℝ]) - P) 0 := by
  have hr : HasDerivAt (fun ε => (p ε).re) P.re 0 := reL.hasFDerivAt.comp_hasDerivAt (0:ℝ) hp
  have := ((hr.const_mul 2).smul_const (1 : ℍ[ℝ])).sub hp
  convert this using 1
  funext ε
  exact star_eq _

/-- For every `d`, `h`, and `x`, `Exp(-d) Exp(d + ε h) x` has derivative `(Jr(d) h) × x` at
`ε = 0`. -/
theorem hasDerivAt_rotation_mulVec (d h x : Vec3) :
    HasDerivAt (fun ε : ℝ => (expSO3 (-d) * expSO3 (d + ε • h)) *ᵥ x) ((jr d *ᵥ h) ⨯₃ x) 0 := by
  obtain ⟨Q, hQ, hv⟩ := exists_tangent d h
  set p : ℝ → ℍ[ℝ] := fun ε => quat (-d) * quat (d + ε • h)
  have hp : HasDerivAt p (quat (-d) * Q) 0 := hQ.const_mul _
  have p0 : p 0 = 1 := by simp [p, quat_neg_mul]
  generalize quat (-d) * Q = P at hp hv
  have hre : P.re = 0 := by
    have hn := hp.mul (hasDerivAt_star hp)
    have hconst : (p * fun ε => star (p ε)) = fun _ => (1 : ℍ[ℝ]) := by
      funext ε
      simp only [Pi.mul_apply, p, self_mul_star, normSq.map_mul, normSq_quat, mul_one]
      rfl
    rw [hconst] at hn
    have h0 := hn.unique (hasDerivAt_const (0:ℝ) (1 : ℍ[ℝ]))
    rw [p0, star_one, mul_one, one_mul] at h0
    have := congrArg (fun q : ℍ[ℝ] => q.re) h0
    simp at this
    linarith
  have hf := (hp.mul_const (ofVec x)).mul (hasDerivAt_star hp)
  have := vecPartL.hasFDerivAt.comp_hasDerivAt (0:ℝ) hf
  convert this using 1
  · funext ε
    rw [expSO3_mul, rot_mulVec]
    rfl
  · rw [p0, star_one, mul_one, one_mul, ← hv, hre]
    change _ = vecPart _
    ext i; fin_cases i <;> simp [vecPart, ofVec, cross_apply] <;> ring

/-- For every `d` and `h`, each entry of `Exp(-d) Exp(d + ε h)` has derivative the entry of
`[Jr(d) h]ₓ` at `ε = 0`. -/
theorem hasDerivAt_rotation (d h : Vec3) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ => (expSO3 (-d) * expSO3 (d + ε • h)) i j) (skew (jr d *ᵥ h) i j) 0 := by
  have := hasDerivAt_pi.1 (hasDerivAt_rotation_mulVec d h (Pi.single j 1)) i
  simp only [mulVec_single_one, col_apply] at this
  rwa [← skew_mulVec, mulVec_single_one, col_apply] at this

theorem expSO3_zero : expSO3 0 = 1 := by
  simp [expSO3]

end Imu.Reset
