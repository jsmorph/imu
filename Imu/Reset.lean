module

public import Imu.Geometry
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The differential of the attitude reset for right-local errors.

The true attitude is `R Exp(δθ)` for an estimate `R`, and a correction `d` replaces the estimate
by `R Exp(d)`, so the new error is `Log(Exp(-d) Exp(δθ))`.  Its derivative at `δθ = d` along
`h` is the right Jacobian `Jr(d) h`.  The theorems represent `Exp(d)` by the Hamilton unit
quaternion `q(d) = (cos (α/2), sin (α/2) d / α)` with `α = √(d ⬝ᵥ d)` and `q(0) = 1`, in
Mathlib's `ℍ[ℝ]`, and prove for every `d` and `h`, with no condition relating them:

* `q(-d) q(d) = 1`;
* twice the vector part of `q(-d) q(d + ε h)` has derivative `Jr(d) h` at `ε = 0`;
* the local logarithm `qlog (w, v) = 2 arctan (‖v‖ / w) v / ‖v‖` of the same product has
  derivative `Jr(d) h` at `ε = 0`, and `qlog (q d) = d` for `α < π`.

For `d ≠ 0` the derivative follows from the chain rule for `α`, `cos (α/2)`, and
`sin (α/2) / α` along `d + ε h`.  At `d = 0`, where `α` has no derivative, `q(ε h)` is Mathlib's
exponential of `ε h / 2`, whose derivative at `0` is `h / 2`.  The logarithm's derivative
follows from the vector part's, because the product is `1` at `ε = 0` and the factor
`2 arctan (‖v‖ / w) / ‖v‖` is continuous there with value 2.

The map from unit quaternions to rotation matrices, `x ↦ q x q⁻¹`, which carries the product
`q(-d) q(d + ε h)` to `Exp(-d) Exp(d + ε h)`, is not formalized here.  The theorems concern exact
real functions and say nothing about a binary64 evaluation of `Jr`. -/

namespace Imu.Reset
open Matrix Real Quaternion
open Imu.Geometry

/-- The rotation angle `α = √(d ⬝ᵥ d)` of a rotation vector. -/
noncomputable def angle (d : Vec3) : ℝ := √(d ⬝ᵥ d)

/-- The right Jacobian `I - ((1 - cos α)/α²) D + ((α - sin α)/α³) D²` with `D = [d]ₓ`.  At
`d = 0` both coefficients are `0 / 0 = 0` and `D = 0`, so `jr 0 = 1`. -/
noncomputable def jr (d : Vec3) : Mat3 :=
  1 - ((1 - cos (angle d)) / angle d ^ 2) • skew d +
    ((angle d - sin (angle d)) / angle d ^ 3) • (skew d * skew d)

/-- The pure quaternion of a vector. -/
def ofVec (v : Vec3) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

/-- The Hamilton unit quaternion `(cos (α/2), sin (α/2) d / α)` of a rotation vector `d`.  At
`d = 0` the vector part is `0 / 0 • 0 = 0`, so `quat 0 = 1`. -/
noncomputable def quat (d : Vec3) : ℍ[ℝ] :=
  ⟨cos (angle d / 2), sin (angle d / 2) / angle d * d 0, sin (angle d / 2) / angle d * d 1,
    sin (angle d / 2) / angle d * d 2⟩

/-- The vector part of a quaternion. -/
def vecPart (q : ℍ[ℝ]) : Vec3 := ![q.imI, q.imJ, q.imK]

theorem dot_nonneg (d : Vec3) : 0 ≤ d ⬝ᵥ d :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)

theorem angle_sq (d : Vec3) : angle d ^ 2 = d ⬝ᵥ d := Real.sq_sqrt (dot_nonneg d)

theorem angle_neg (d : Vec3) : angle (-d) = angle d := by
  simp [angle]

theorem angle_eq_zero {d : Vec3} : angle d = 0 ↔ d = 0 := by
  rw [angle, Real.sqrt_eq_zero (dot_nonneg d), dotProduct_self_eq_zero]

theorem jr_zero : jr 0 = 1 := by
  simp [jr]

theorem dot_fin3 (u v : Vec3) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_succ]; ring

theorem quat_eq (x : Vec3) :
    quat x = cos (angle x / 2) • (1 : ℍ[ℝ]) + (sin (angle x / 2) / angle x) • ofVec x := by
  ext <;> simp [quat, ofVec]

theorem vecPart_mul (p q : ℍ[ℝ]) : vecPart (p * q) = p.re • vecPart q + q.re • vecPart p + vecPart p ⨯₃ vecPart q := by
  ext i; fin_cases i <;> simp [vecPart, cross_apply] <;> ring

theorem re_quat_neg (d : Vec3) : (quat (-d)).re = cos (angle d / 2) := by
  simp [quat, angle_neg]

theorem vecPart_quat (d : Vec3) : vecPart (quat d) = (sin (angle d / 2) / angle d) • d := by
  ext i; fin_cases i <;> simp [vecPart, quat]

/-- The product at the identity: `q(-d) q(d) = 1`. -/
theorem quat_neg_mul (d : Vec3) : quat (-d) * quat d = 1 := by
  by_cases h : d = 0
  · subst h; ext <;> simp [quat, angle]
  have ha : angle d ≠ 0 := fun e => h (angle_eq_zero.1 e)
  have hsq := angle_sq d
  rw [dot_fin3] at hsq
  ext
  · simp only [quat, angle_neg, re_mul, Pi.neg_apply, re_one]
    have := sin_sq_add_cos_sq (angle d / 2)
    field_simp
    linear_combination (angle d ^ 2) * this - (sin (angle d / 2)) ^ 2 * hsq
  all_goals simp only [quat, angle_neg, imI_mul, imJ_mul, imK_mul, Pi.neg_apply, imI_one,
    imJ_one, imK_one]; ring


theorem vecPart_one : vecPart (1 : ℍ[ℝ]) = 0 := by
  ext i; fin_cases i <;> rfl

theorem vecPart_ofVec (v : Vec3) : vecPart (ofVec v) = v := by
  ext i; fin_cases i <;> rfl

theorem ofVec_line (d h : Vec3) (ε : ℝ) : ofVec (d + ε • h) = ofVec d + ε • ofVec h := by
  ext <;> simp [ofVec]

theorem dot_line (d h : Vec3) (ε : ℝ) :
    (d + ε • h) ⬝ᵥ (d + ε • h) = d ⬝ᵥ d + 2 * ε * (d ⬝ᵥ h) + ε ^ 2 * (h ⬝ᵥ h) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm h d]
  ring

theorem hasDerivAt_angle {d : Vec3} (hd : d ≠ 0) (h : Vec3) :
    HasDerivAt (fun ε : ℝ => angle (d + ε • h)) ((d ⬝ᵥ h) / angle d) 0 := by
  have hq : HasDerivAt (fun ε : ℝ => (d + ε • h) ⬝ᵥ (d + ε • h)) (2 * (d ⬝ᵥ h)) 0 := by
    have := ((((hasDerivAt_id' (0:ℝ)).const_mul (2 * (d ⬝ᵥ h))).fun_add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (h ⬝ᵥ h))).const_add (d ⬝ᵥ d))
    convert this using 1
    · funext ε; rw [dot_line]; ring
    · simp
  have hpos : (d + (0:ℝ) • h) ⬝ᵥ (d + (0:ℝ) • h) ≠ 0 := by
    simpa using hd
  have e : 2 * (d ⬝ᵥ h) / (2 * √((d + (0:ℝ) • h) ⬝ᵥ (d + (0:ℝ) • h))) = (d ⬝ᵥ h) / angle d := by
    rw [zero_smul, add_zero, angle]
    have : √(d ⬝ᵥ d) ≠ 0 := by simpa [Real.sqrt_eq_zero (dot_nonneg d)] using hd
    field_simp
  exact (hq.sqrt hpos).congr_deriv e

theorem angle_ne {d : Vec3} (hd : d ≠ 0) : angle d ≠ 0 := fun e => hd (angle_eq_zero.1 e)

theorem hasDerivAt_quat_line {d : Vec3} (hd : d ≠ 0) (h : Vec3) :
    HasDerivAt (fun ε : ℝ => quat (d + ε • h))
      ((-sin (angle d / 2) * ((d ⬝ᵥ h) / angle d / 2)) • (1 : ℍ[ℝ]) +
        ((sin (angle d / 2) / angle d) • ofVec h +
          ((cos (angle d / 2) * ((d ⬝ᵥ h) / angle d / 2) * angle d -
              sin (angle d / 2) * ((d ⬝ᵥ h) / angle d)) / angle d ^ 2) • ofVec d)) 0 := by
  have hα := hasDerivAt_angle hd h
  have hα0 : angle (d + (0:ℝ) • h) = angle d := by rw [zero_smul, add_zero]
  have hc := (hα.div_const 2).cos
  have hs := (hα.div_const 2).sin
  have hσ := hs.div hα (by rw [hα0]; exact angle_ne hd)
  have hP : HasDerivAt (fun ε : ℝ => ofVec d + ε • ofVec h) (ofVec h) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (ofVec h)).const_add (ofVec d)
  have := (hc.smul_const (1 : ℍ[ℝ])).add (hσ.smul hP)
  convert this using 1
  · funext ε; rw [quat_eq, ofVec_line]; simp only [Pi.add_apply, Pi.div_apply, Pi.smul_apply']
  · simp only [zero_smul, add_zero, Pi.div_apply]


/-- The derivative of `ε ↦ q(d + ε h)` at `0` for `d ≠ 0`. -/
noncomputable def tangent (d h : Vec3) : ℍ[ℝ] :=
  (-sin (angle d / 2) * ((d ⬝ᵥ h) / angle d / 2)) • (1 : ℍ[ℝ]) +
    ((sin (angle d / 2) / angle d) • ofVec h +
      ((cos (angle d / 2) * ((d ⬝ᵥ h) / angle d / 2) * angle d -
          sin (angle d / 2) * ((d ⬝ᵥ h) / angle d)) / angle d ^ 2) • ofVec d)

theorem jr_mulVec (d h : Vec3) :
    jr d *ᵥ h = h - ((1 - cos (angle d)) / angle d ^ 2) • (d ⨯₃ h) +
      ((angle d - sin (angle d)) / angle d ^ 3) • ((d ⬝ᵥ h) • d - angle d ^ 2 • h) := by
  rw [jr, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec,
    skew_mulVec, skew_mulVec, cross_cross_eq_smul_sub_smul', angle_sq]

/-- For `d ≠ 0`, twice the vector part of `q(-d)` times the derivative of `q(d + ε h)` at `0`
is `Jr(d) h`. -/
theorem tangent_vec {d : Vec3} (hd : d ≠ 0) (h : Vec3) : (2:ℝ) • vecPart (quat (-d) * tangent d h) = jr d *ᵥ h := by
  rw [vecPart_mul, re_quat_neg, vecPart_quat, angle_neg, jr_mulVec]
  have hre : (tangent d h).re = -sin (angle d / 2) * ((d ⬝ᵥ h) / angle d / 2) := by
    simp [tangent, ofVec]
  have hv : vecPart (tangent d h) = (sin (angle d / 2) / angle d) • h +
      ((cos (angle d / 2) * ((d ⬝ᵥ h) / angle d / 2) * angle d -
          sin (angle d / 2) * ((d ⬝ᵥ h) / angle d)) / angle d ^ 2) • d := by
    ext i; fin_cases i <;> simp [tangent, vecPart, ofVec]
  rw [hre, hv]
  simp only [map_add, map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, cross_self]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]
  have ha := angle_ne hd
  have hs2 : sin (angle d) = 2 * sin (angle d / 2) * cos (angle d / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hpy := sin_sq_add_cos_sq (angle d / 2)
  have hc2 : cos (angle d) = 1 - 2 * sin (angle d / 2) ^ 2 := by
    have := Real.cos_two_mul (angle d / 2)
    rw [show 2 * (angle d / 2) = angle d by ring] at this
    linarith
  rw [hs2, hc2]
  field_simp
  linear_combination (angle d ^ 2 * (d ⬝ᵥ h) * d i) * hpy


theorem angle_nonneg (d : Vec3) : 0 ≤ angle d := Real.sqrt_nonneg _

theorem norm_half_ofVec (x : Vec3) : ‖(1/2 : ℝ) • ofVec x‖ = angle x / 2 := by
  have h1 : ‖(1/2 : ℝ) • ofVec x‖ ^ 2 = (angle x / 2) ^ 2 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def', div_pow, angle_sq, dot_fin3]
    simp [ofVec]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by have := angle_nonneg x; positivity)).1 h1

/-- `q(d)` is Mathlib's exponential of the pure quaternion `d / 2`. -/
theorem quat_eq_exp (x : Vec3) : quat x = NormedSpace.exp ((1/2 : ℝ) • ofVec x) := by
  rw [exp_of_re_eq_zero _ (by simp [ofVec]), norm_half_ofVec]
  ext <;> simp [quat, ofVec] <;> ring

theorem quat_zero : quat 0 = 1 := by
  ext <;> simp [quat, angle]

noncomputable def vecPartL : ℍ[ℝ] →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := vecPart
      map_add' := fun p q => by ext i; fin_cases i <;> simp [vecPart]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [vecPart] }

/-- `ε ↦ q(d + ε h)` has a derivative at `0` whose product with `q(-d)` has twice its vector part
equal to `Jr(d) h`.  The case `d = 0` takes the derivative of `ε ↦ exp (ε • h / 2)`. -/
theorem exists_tangent (d h : Vec3) :
    ∃ Q, HasDerivAt (fun ε : ℝ => quat (d + ε • h)) Q 0 ∧ (2:ℝ) • vecPart (quat (-d) * Q) = jr d *ᵥ h := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨(1/2 : ℝ) • ofVec h, ?_, ?_⟩
    · have := hasDerivAt_exp_smul_const ((1/2 : ℝ) • ofVec h) (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
      convert this using 1
      funext ε
      rw [zero_add, quat_eq_exp, smul_comm]
      congr 2
      ext <;> simp [ofVec]
    · rw [neg_zero, quat_zero, one_mul, jr_zero, one_mulVec]
      ext i; fin_cases i <;> simp [vecPart, ofVec]
  · exact ⟨_, hasDerivAt_quat_line hd h, tangent_vec hd h⟩

/-- The derivative of the vector part of `q(-d) q(d + ε h)` at `ε = 0`. -/
theorem hasDerivAt_vecPart (d h : Vec3) :
    HasDerivAt (fun ε : ℝ => vecPart (quat (-d) * quat (d + ε • h))) ((1/2 : ℝ) • (jr d *ᵥ h)) 0 := by
  obtain ⟨Q, hQ, hv⟩ := exists_tangent d h
  have := vecPartL.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hQ.const_mul (quat (-d)))
  rw [← hv, smul_smul]
  norm_num
  exact this

/-- The tangent formula of the reset: for every `d` and `h`, twice the vector part of
`q(-d) q(d + ε h)` has derivative `Jr(d) h` at `ε = 0`. -/
theorem hasDerivAt_reset_vecPart (d h : Vec3) :
    HasDerivAt (fun ε : ℝ => (2:ℝ) • vecPart (quat (-d) * quat (d + ε • h))) (jr d *ᵥ h) 0 := by
  have := (hasDerivAt_vecPart d h).const_smul (2:ℝ)
  rwa [smul_smul, show (2:ℝ) * (1/2) = 1 by norm_num, one_smul] at this


/-- The local logarithm `2 arctan (‖v‖ / w) v / ‖v‖` of a quaternion `(w, v)`, the rotation vector
of a unit quaternion with `w > 0`, with `qlog q = 0` when `v = 0`. -/
noncomputable def qlog (q : ℍ[ℝ]) : Vec3 :=
  (2 * arctan (√(vecPart q ⬝ᵥ vecPart q) / q.re) / √(vecPart q ⬝ᵥ vecPart q)) • vecPart q

/-- `arctan t / t`, with its limit `1` at `0`. -/
noncomputable def arctanRatio : ℝ → ℝ := Function.update (fun t => arctan t / t) 0 1

theorem continuousAt_arctanRatio : ContinuousAt arctanRatio 0 := by
  unfold arctanRatio
  rw [continuousAt_update_same]
  have := (Real.hasDerivAt_arctan 0)
  rw [hasDerivAt_iff_tendsto_slope] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at this
  refine this.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp [slope_def_field, Real.arctan_zero]

theorem qlog_eq (q : ℍ[ℝ]) :
    qlog q = (2 * arctanRatio (√(vecPart q ⬝ᵥ vecPart q) / q.re) / q.re) • vecPart q := by
  unfold qlog
  set N := √(vecPart q ⬝ᵥ vecPart q)
  by_cases hN : N = 0
  · have : vecPart q = 0 := by
      rwa [Real.sqrt_eq_zero (dot_nonneg _), dotProduct_self_eq_zero] at hN
    rw [this, smul_zero, smul_zero]
  by_cases hr : q.re = 0
  · simp [hr]
  · have hx : N / q.re ≠ 0 := div_ne_zero hN hr
    rw [arctanRatio, Function.update_of_ne hx]
    congr 1
    field_simp

/-- A product `G ε • v ε` with `v 0 = 0` and `G` continuous at `0` has derivative `G 0 • v'`,
without a derivative of `G`. -/
theorem hasDerivAt_smul_of_zero {G : ℝ → ℝ} {v : ℝ → Vec3} {v' : Vec3}
    (hv : HasDerivAt v v' 0) (h0 : v 0 = 0) (hG : ContinuousAt G 0) :
    HasDerivAt (fun ε => G ε • v ε) (G 0 • v') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hv ⊢
  have e : slope (fun ε => G ε • v ε) 0 = fun ε => G ε • slope v 0 ε := by
    funext ε
    simp only [slope_def_module, h0, smul_zero, sub_zero]
    exact smul_comm _ _ _
  rw [e]
  exact (hG.tendsto.mono_left nhdsWithin_le_nhds).smul hv

/-- The reset differential: for every `d` and `h`, `ε ↦ Log(q(-d) q(d + ε h))` with the local
logarithm `qlog` has derivative `Jr(d) h` at `ε = 0`. -/
theorem hasDerivAt_reset_log (d h : Vec3) :
    HasDerivAt (fun ε : ℝ => qlog (quat (-d) * quat (d + ε • h))) (jr d *ᵥ h) 0 := by
  set p : ℝ → ℍ[ℝ] := fun ε => quat (-d) * quat (d + ε • h)
  have p0 : p 0 = 1 := by simp [p, quat_neg_mul]
  obtain ⟨Q, hQ, -⟩ := exists_tangent d h
  have pc : ContinuousAt p 0 := (hQ.const_mul (quat (-d))).continuousAt
  have vc : ContinuousAt (fun ε => vecPart (p ε)) 0 := vecPartL.continuous.continuousAt.comp pc
  have rc : ContinuousAt (fun ε => (p ε).re) 0 := Quaternion.continuous_re.continuousAt.comp pc
  have Nc : ContinuousAt (fun ε => √(vecPart (p ε) ⬝ᵥ vecPart (p ε))) 0 :=
    Real.continuous_sqrt.continuousAt.comp
      ((continuous_id.dotProduct continuous_id).continuousAt.comp vc)
  have r0 : (p 0).re = 1 := by rw [p0]; rfl
  have v0 : vecPart (p 0) = 0 := by rw [p0, vecPart_one]
  have Gc : ContinuousAt (fun ε => 2 * arctanRatio (√(vecPart (p ε) ⬝ᵥ vecPart (p ε)) / (p ε).re) / (p ε).re) 0 := by
    refine (continuousAt_const.mul (ContinuousAt.comp_of_eq continuousAt_arctanRatio
      (Nc.div rc (by rw [r0]; norm_num)) ?_)).div rc (by rw [r0]; norm_num)
    simp [v0, r0]
  have := hasDerivAt_smul_of_zero (hasDerivAt_vecPart d h) v0 Gc
  simp only [qlog_eq]
  convert this using 1
  simp [v0, r0, arctanRatio, smul_smul]


/-- `q(d)` is a unit quaternion. -/
theorem normSq_quat (d : Vec3) : normSq (quat d) = 1 := by
  by_cases hd : d = 0
  · subst hd; rw [quat_zero, map_one]
  have ha := angle_ne hd
  have hsq := angle_sq d
  rw [dot_fin3] at hsq
  rw [normSq_def']
  simp only [quat]
  have := sin_sq_add_cos_sq (angle d / 2)
  field_simp
  linear_combination (angle d ^ 2) * this - (sin (angle d / 2)) ^ 2 * hsq

/-- `qlog` inverts `quat` for rotation angles below `π`. -/
theorem qlog_quat {d : Vec3} (hπ : angle d < π) : qlog (quat d) = d := by
  by_cases hd : d = 0
  · subst hd; rw [quat_zero, qlog, vecPart_one, smul_zero]
  have ha := angle_ne hd
  have hpos : 0 < angle d := lt_of_le_of_ne (angle_nonneg d) (Ne.symm ha)
  have hs : 0 < sin (angle d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (angle d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hn : vecPart (quat d) ⬝ᵥ vecPart (quat d) = sin (angle d / 2) ^ 2 := by
    rw [vecPart_quat, smul_dotProduct, dotProduct_smul, ← angle_sq, smul_eq_mul, smul_eq_mul]
    field_simp
  have hre : (quat d).re = cos (angle d / 2) := rfl
  rw [qlog, hn, Real.sqrt_sq hs.le, hre, ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan (by linarith) (by linarith), vecPart_quat, smul_smul]
  field_simp
  rw [one_smul]

end Imu.Reset
