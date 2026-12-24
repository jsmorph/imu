module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! Real geometry of the GNSS velocity observation of an antenna on a rigid body.

A body vector has coordinates forward, right, and down, and a navigation vector has coordinates
north, east, and down, in that order of `Fin 3`.  The attitude `R` maps body coordinates to
navigation coordinates: `R *ᵥ x` is the navigation coordinate vector of the vector whose body
coordinates are `x`, so column `j` of `R` holds the navigation coordinates of body axis `j`.  The
measured angular rate `g` and the gyro bias `b` are body vectors in rad/s, the lever arm `r` runs
from the reference point to the antenna in body meters, and the velocity `v` of the reference point
is a navigation vector in m/s.  The cross product is Mathlib's `crossProduct`, written `⨯₃`. -/

namespace Imu.Geometry
open Matrix

noncomputable section

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

namespace Body
@[simp] def forward : Fin 3 := 0
@[simp] def right : Fin 3 := 1
@[simp] def down : Fin 3 := 2
end Body

namespace Nav
@[simp] def north : Fin 3 := 0
@[simp] def east : Fin 3 := 1
@[simp] def down : Fin 3 := 2
end Nav

/-- The coordinate vector of axis `i` of a frame. -/
def axis (i : Fin 3) : Vec3 := Pi.single i 1

theorem body_right_handed : axis Body.forward ⨯₃ axis Body.right = axis Body.down := by
  ext i; fin_cases i <;> simp [axis, cross_apply]

theorem nav_right_handed : axis Nav.north ⨯₃ axis Nav.east = axis Nav.down := by
  ext i; fin_cases i <;> simp [axis, cross_apply]

theorem body_down_cross_forward : axis Body.down ⨯₃ axis Body.forward = axis Body.right := by
  ext i; fin_cases i <;> simp [axis, cross_apply]

/-- The matrix `[u]ₓ`, whose product with `x` is `u ⨯₃ x` by `skew_mulVec`. -/
def skew (u : Vec3) : Mat3 :=
  !![0, -u 2, u 1;
     u 2, 0, -u 0;
     -u 1, u 0, 0]

theorem skew_mulVec (u x : Vec3) : skew u *ᵥ x = u ⨯₃ x := by
  ext i; fin_cases i <;> simp [skew, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross_eq_neg_skew_mulVec (u x : Vec3) : u ⨯₃ x = -(skew x *ᵥ u) := by
  rw [skew_mulVec, cross_anticomm]

theorem skew_transpose (u : Vec3) : (skew u)ᵀ = -skew u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew]

theorem skew_smul (t : ℝ) (u : Vec3) : skew (t • u) = t • skew u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew]

@[simp] theorem skew_zero : skew 0 = 0 := by
  simpa using skew_smul 0 0

/-- `det (I + [u]ₓ) = 1 + u ⬝ᵥ u`: the first-order rotation `I + [u]ₓ` has determinant 1 only at
`u = 0`, so it is a rotation only there. -/
theorem det_one_add_skew (u : Vec3) : (1 + skew u).det = 1 + u ⬝ᵥ u := by
  simp [det_fin_three, skew, dotProduct, Fin.sum_univ_three]
  ring

/-- The predicted antenna velocity `h = v + R ((g - b) ⨯₃ r)` in navigation coordinates. -/
def predict (v : Vec3) (R : Mat3) (g b r : Vec3) : Vec3 :=
  v + R *ᵥ ((g - b) ⨯₃ r)

/-- The innovation `z - h` of a measured antenna velocity `z` in navigation coordinates. -/
def innovation (z v : Vec3) (R : Mat3) (g b r : Vec3) : Vec3 :=
  z - predict v R g b r

/-- The right-local first-order perturbation `R (I + [dθ]ₓ)` of the attitude `R` by the body
attitude error `dθ`, which `det_one_add_skew` shows is no rotation for `dθ ≠ 0`. -/
def perturb (R : Mat3) (dθ : Vec3) : Mat3 := R * (1 + skew dθ)

@[simp] theorem perturb_zero (R : Mat3) : perturb R 0 = R := by
  simp [perturb]

/-- The first-order change `dv - R [(g - b) ⨯₃ r]ₓ dθ + R [r]ₓ db` of the prediction for a
velocity error `dv`, a right-local attitude error `dθ`, and a gyro bias error `db`. -/
def linearTerm (R : Mat3) (g b r dv dθ db : Vec3) : Vec3 :=
  dv - R *ᵥ (skew ((g - b) ⨯₃ r) *ᵥ dθ) + R *ᵥ (skew r *ᵥ db)

/-- The mixed second-order term `R [dθ]ₓ [r]ₓ db` of the perturbed prediction. -/
def mixedTerm (R : Mat3) (r dθ db : Vec3) : Vec3 :=
  R *ᵥ (skew dθ *ᵥ (skew r *ᵥ db))

/-- The attitude-error block `-R [(g - b) ⨯₃ r]ₓ` of the observation matrix. -/
def attitudeBlock (R : Mat3) (g b r : Vec3) : Mat3 := -(R * skew ((g - b) ⨯₃ r))

/-- The gyro-bias-error block `R [r]ₓ` of the observation matrix. -/
def biasBlock (R : Mat3) (r : Vec3) : Mat3 := R * skew r

theorem linearTerm_eq_blocks (R : Mat3) (g b r dv dθ db : Vec3) :
    linearTerm R g b r dv dθ db = dv + attitudeBlock R g b r *ᵥ dθ + biasBlock R r *ᵥ db := by
  simp [linearTerm, attitudeBlock, biasBlock, neg_mulVec, sub_eq_add_neg]

theorem linearTerm_smul (R : Mat3) (g b r dv dθ db : Vec3) (t : ℝ) :
    linearTerm R g b r (t • dv) (t • dθ) (t • db) = t • linearTerm R g b r dv dθ db := by
  simp [linearTerm, mulVec_smul, smul_sub, smul_add]

theorem mixedTerm_smul (R : Mat3) (r dθ db : Vec3) (s t : ℝ) :
    mixedTerm R r (s • dθ) (t • db) = (s * t) • mixedTerm R r dθ db := by
  simp [mixedTerm, skew_smul, smul_mulVec, mulVec_smul, smul_smul, mul_comm]

theorem predict_zero_lever (v : Vec3) (R : Mat3) (g b : Vec3) : predict v R g b 0 = v := by
  simp [predict]

/-- The exact expansion of the prediction at the perturbed velocity `v + dv`, attitude
`R (I + [dθ]ₓ)`, and bias `b + db`: the linear term plus the mixed term in `dθ` and `db`. -/
theorem predict_perturb (v : Vec3) (R : Mat3) (g b r dv dθ db : Vec3) :
    predict (v + dv) (perturb R dθ) g (b + db) r =
      predict v R g b r + linearTerm R g b r dv dθ db + mixedTerm R r dθ db := by
  ext i
  fin_cases i <;>
    simp [predict, perturb, linearTerm, mixedTerm, skew, cross_apply, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply] <;>
    ring

theorem innovation_perturb (z v : Vec3) (R : Mat3) (g b r dv dθ db : Vec3) :
    innovation z (v + dv) (perturb R dθ) g (b + db) r =
      innovation z v R g b r - linearTerm R g b r dv dθ db - mixedTerm R r dθ db := by
  rw [innovation, innovation, predict_perturb]
  abel

/-- Along the errors `t • dv`, `t • dθ`, and `t • db`, the linear term scales with `t` and the
mixed term with `t ^ 2`. -/
theorem predict_perturb_smul (v : Vec3) (R : Mat3) (g b r dv dθ db : Vec3) (t : ℝ) :
    predict (v + t • dv) (perturb R (t • dθ)) g (b + t • db) r =
      predict v R g b r + t • linearTerm R g b r dv dθ db +
        (t ^ 2) • mixedTerm R r dθ db := by
  rw [predict_perturb, linearTerm_smul, mixedTerm_smul, sq]

/-- The product rule for a matrix and a vector that depend on a real parameter. -/
theorem hasDerivAt_mulVec {m n : Type*} [Fintype n] {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ}
    {w : ℝ → n → ℝ} {w' : n → ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => A s *ᵥ w s) (A' *ᵥ w t + A t *ᵥ w') t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ => (hA i j).mul (hasDerivAt_pi.1 hw j)
  refine h.congr_deriv ?_
  simp [mulVec, dotProduct, Finset.sum_add_distrib]

theorem hasDerivAt_affine (c d : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add c

/-- Rigid-body kinematics.  If the reference point moves with velocity `v` at time `t` and the
attitude satisfies `Ṙ = R [g - b]ₓ`, so that `g - b` is the angular rate of the body relative to
the navigation frame in body coordinates, then the antenna at `p + R r` moves with the predicted
velocity at time `t`.  A gyro measures the rate relative to inertial space, so the prediction omits
the rotation of the navigation frame, such as Earth's rotation. -/
theorem hasDerivAt_antenna {p : ℝ → Vec3} {A : ℝ → Mat3} {t : ℝ} {v g b : Vec3}
    (hp : HasDerivAt p v t)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((A t * skew (g - b)) i j) t) (r : Vec3) :
    HasDerivAt (fun s => p s + A s *ᵥ r) (predict v (A t) g b r) t := by
  have h := hp.add (hasDerivAt_mulVec hA (hasDerivAt_const t r))
  refine h.congr_deriv ?_
  rw [predict, mulVec_zero, add_zero, ← mulVec_mulVec, skew_mulVec]

/-- The derivative of the prediction along the errors `t • dv` and `t • db` and any attitude curve
`A` through `R` with right-local derivative `R [dθ]ₓ` is the linear term.  The curve may be
`perturb R (t • dθ)`, as in `hasDerivAt_predict_perturb`, or a family of rotations. -/
theorem hasDerivAt_predict {A : ℝ → Mat3} {R : Mat3} {dθ : Vec3} (hA0 : A 0 = R)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((R * skew dθ) i j) 0) (v g b r dv db : Vec3) :
    HasDerivAt (fun t => predict (v + t • dv) (A t) g (b + t • db) r)
      (linearTerm R g b r dv dθ db) 0 := by
  have hw : (fun t : ℝ => (g - (b + t • db)) ⨯₃ r) = fun t => (g - b) ⨯₃ r + t • (r ⨯₃ db) := by
    funext t
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  have h := (hasDerivAt_affine v dv 0).add
    (hasDerivAt_mulVec hA (hw ▸ hasDerivAt_affine ((g - b) ⨯₃ r) (r ⨯₃ db) 0))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, hA0]
  rw [← mulVec_mulVec, skew_mulVec, cross_eq_neg_skew_mulVec, mulVec_neg, ← skew_mulVec r db,
    linearTerm]
  abel

theorem hasDerivAt_predict_perturb (v : Vec3) (R : Mat3) (g b r dv dθ db : Vec3) :
    HasDerivAt (fun t : ℝ => predict (v + t • dv) (perturb R (t • dθ)) g (b + t • db) r)
      (linearTerm R g b r dv dθ db) 0 := by
  refine hasDerivAt_predict (by simp [perturb]) (fun i j => ?_) v g b r dv db
  have h : (fun s : ℝ => perturb R (s • dθ) i j) = fun s => R i j + s * (R * skew dθ) i j := by
    funext s
    simp [perturb, skew_smul, mul_add]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((R * skew dθ) i j)).const_add (R i j)

/-- A body that is level and faces north maps forward, right, and down to north, east, and down,
which holds exactly for the identity attitude. -/
theorem level_north_iff (R : Mat3) :
    (R *ᵥ axis Body.forward = axis Nav.north ∧ R *ᵥ axis Body.right = axis Nav.east ∧
      R *ᵥ axis Body.down = axis Nav.down) ↔ R = 1 := by
  constructor
  · rintro ⟨hf, hr, hd⟩
    refine ext_of_mulVec_single fun j => ?_
    rw [one_mulVec]
    fin_cases j
    · exact hf
    · exact hr
    · exact hd
  · rintro rfl
    simp

/-- A stationary reference point, an attitude whose body right axis points east, a pure body-down
rate `ω`, and an antenna `ℓ` meters forward give the predicted velocity `ω ℓ` east. -/
theorem predict_turn (R : Mat3) (g b : Vec3) (ω ℓ : ℝ)
    (hR : R *ᵥ axis Body.right = axis Nav.east) (hω : g - b = ω • axis Body.down) :
    predict 0 R g b (ℓ • axis Body.forward) = (ω * ℓ) • axis Nav.east := by
  rw [predict, hω, map_smul, map_smul, LinearMap.smul_apply, body_down_cross_forward, smul_smul,
    mulVec_smul, hR, zero_add, mul_comm]

/-- The level, north-facing case of `predict_turn`, by component. -/
theorem predict_level_turn (g b : Vec3) (ω ℓ : ℝ) (hω : g - b = ω • axis Body.down) :
    predict 0 1 g b (ℓ • axis Body.forward) Nav.north = 0 ∧
      predict 0 1 g b (ℓ • axis Body.forward) Nav.east = ω * ℓ ∧
      predict 0 1 g b (ℓ • axis Body.forward) Nav.down = 0 := by
  rw [predict_turn 1 g b ω ℓ (by simp) hω]
  simp [axis]

theorem predict_level_turn_east_pos (g b : Vec3) {ω ℓ : ℝ} (hω : g - b = ω • axis Body.down)
    (hω0 : 0 < ω) (hℓ : 0 < ℓ) : 0 < predict 0 1 g b (ℓ • axis Body.forward) Nav.east := by
  rw [(predict_level_turn g b ω ℓ hω).2.1]
  positivity

theorem predict_level_turn_zero_lever (g b : Vec3) (ω : ℝ) (hω : g - b = ω • axis Body.down) :
    predict 0 1 g b ((0 : ℝ) • axis Body.forward) = 0 := by
  rw [predict_turn 1 g b ω 0 (by simp) hω, mul_zero, zero_smul]

/-- The turn of the README: 0.60 m forward at 90°/s about body down gives between 0.94 and
0.95 m/s east. -/
theorem predict_readme_turn :
    0.94 < predict 0 1 ((Real.pi / 2) • axis Body.down) 0 ((0.6 : ℝ) • axis Body.forward) Nav.east ∧
      predict 0 1 ((Real.pi / 2) • axis Body.down) 0 ((0.6 : ℝ) • axis Body.forward) Nav.east
        < 0.95 := by
  rw [(predict_level_turn _ 0 (Real.pi / 2) 0.6 (sub_zero _)).2.1]
  constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]

/-- A measurement `ω ℓ` east from the antenna of `predict_turn` has zero innovation, and the same
measurement compared with a prediction that omits the lever arm has innovation `ω ℓ` east. -/
theorem innovation_turn (R : Mat3) (g b : Vec3) (ω ℓ : ℝ)
    (hR : R *ᵥ axis Body.right = axis Nav.east) (hω : g - b = ω • axis Body.down) :
    innovation ((ω * ℓ) • axis Nav.east) 0 R g b (ℓ • axis Body.forward) = 0 ∧
      innovation ((ω * ℓ) • axis Nav.east) 0 R g b 0 = (ω * ℓ) • axis Nav.east := by
  rw [innovation, innovation, predict_turn R g b ω ℓ hR hω, predict_zero_lever]
  simp

/-- Yaw by `ψ` about the down axis: the attitude of a level body whose heading is `ψ` east of
north. -/
def yaw (ψ : ℝ) : Mat3 :=
  !![Real.cos ψ, -Real.sin ψ, 0;
     Real.sin ψ, Real.cos ψ, 0;
     0, 0, 1]

theorem yaw_zero : yaw 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yaw]

theorem yaw_transpose_mul (ψ : ℝ) : (yaw ψ)ᵀ * yaw ψ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yaw, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq ψ]

theorem yaw_det (ψ : ℝ) : (yaw ψ).det = 1 := by
  simp [yaw, det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq ψ]

theorem yaw_forward (ψ : ℝ) :
    yaw ψ *ᵥ axis Body.forward = Real.cos ψ • axis Nav.north + Real.sin ψ • axis Nav.east := by
  ext i; fin_cases i <;> simp [yaw, axis]

theorem yaw_right (ψ : ℝ) :
    yaw ψ *ᵥ axis Body.right = -Real.sin ψ • axis Nav.north + Real.cos ψ • axis Nav.east := by
  ext i; fin_cases i <;> simp [yaw, axis]

theorem yaw_down (ψ : ℝ) : yaw ψ *ᵥ axis Body.down = axis Nav.down := by
  ext i; fin_cases i <;> simp [yaw, axis]

/-- The attitude `yaw (ω s)` satisfies `Ṙ = R [ω e_down]ₓ`: a positive body-down rate turns the
heading from north toward east. -/
theorem hasDerivAt_yaw (ω t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => yaw (ω * s) i j) ((yaw (ω * t) * skew (ω • axis Body.down)) i j) t := by
  have hc := ((hasDerivAt_id t).const_mul ω).cos
  have hs := ((hasDerivAt_id t).const_mul ω).sin
  simp only [id, mul_one] at hc hs
  fin_cases i <;> fin_cases j <;>
    simp [yaw, skew, axis, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | exact hasDerivAt_const _ _
    | exact hc.congr_deriv (by ring)
    | exact hs.congr_deriv (by ring)
    | exact hs.neg.congr_deriv (by ring)

/-- An antenna `ℓ` meters forward of a fixed point on a level body that starts north-facing and
yaws at `ω` rad/s moves `ω ℓ` m/s east at the start. -/
theorem hasDerivAt_yaw_antenna (ω ℓ : ℝ) :
    HasDerivAt (fun s => yaw (ω * s) *ᵥ (ℓ • axis Body.forward)) ((ω * ℓ) • axis Nav.east) 0 := by
  have h := hasDerivAt_antenna (p := fun _ => 0) (A := fun s => yaw (ω * s)) (t := 0) (v := 0)
    (g := ω • axis Body.down) (b := 0) (hasDerivAt_const 0 0)
    (by simpa using hasDerivAt_yaw ω 0) (ℓ • axis Body.forward)
  simp only [zero_add, mul_zero, yaw_zero] at h
  rwa [predict_turn 1 _ 0 ω ℓ (by simp) (sub_zero _)] at h

end

end Imu.Geometry
