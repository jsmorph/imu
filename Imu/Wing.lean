module

public import Imu.Geometry

@[expose] public section

namespace Imu.Wing
open Matrix Geometry

noncomputable section

/-- The antenna displacement can vary in body axes. -/
theorem antenna_derivative {p r : ℝ → Vec3} {A : ℝ → Mat3} {t : ℝ} {v ω u : Vec3}
    (hp : HasDerivAt p v t)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((A t * skew ω) i j) t)
    (hr : HasDerivAt r u t) :
    HasDerivAt (fun s => p s + A s *ᵥ r s)
      (predict v (A t) ω 0 (r t) + A t *ᵥ u) t := by
  refine (hp.add (hasDerivAt_mulVec hA hr)).congr_deriv ?_
  rw [predict, sub_zero, ← mulVec_mulVec, skew_mulVec, add_assoc]

/-- A single velocity observation admits a rigid explanation at a different
fuselage velocity.  The extra term includes both displacement and local speed. -/
theorem rigid_equivalent (v ω b r dr u : Vec3) (R : Mat3) :
    predict v R ω b (r + dr) + R *ᵥ u =
    predict (v + R *ᵥ ((ω - b) ⨯₃ dr + u)) R ω b r := by
  simp only [predict, map_add, mulVec_add]
  abel

def roll (φ : ℝ) : Mat3 :=
  !![1, 0, 0;
     0, Real.cos φ, -Real.sin φ;
     0, Real.sin φ, Real.cos φ]

theorem rotation (φ : ℝ) : (roll φ)ᵀ * roll φ = 1 ∧ (roll φ).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [roll, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq φ]
  · simp [roll, det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq φ]

def angle (t : ℝ) := Real.pi / 12 * Real.sin (t - 2)
def rate (t : ℝ) := Real.pi / 12 * Real.cos (t - 2)

theorem angle_deriv (t : ℝ) : HasDerivAt angle (rate t) t := by
  refine (((hasDerivAt_id t).sub_const 2).sin.const_mul (Real.pi / 12)).congr_deriv ?_
  simp [rate]

theorem roll_deriv (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => roll (angle s) i j)
      ((roll (angle t) * skew ![rate t, 0, 0]) i j) t := by
  have hc := (angle_deriv t).cos
  have hs := (angle_deriv t).sin
  fin_cases i <;> fin_cases j <;>
    simp [roll, skew, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | exact hasDerivAt_const _ _
    | exact hc.congr_deriv (by ring)
    | exact hs.congr_deriv (by ring)
    | exact hs.neg.congr_deriv (by ring)

def station (y z : ℝ) : Vec3 := ![0, y, z]

def position (y : ℝ) (z : ℝ → ℝ) (t : ℝ) : Vec3 :=
  t • ![50, 0, 0] + roll (angle t) *ᵥ station y (z t)

/-- East and down velocity for a lateral station with body-down displacement z
and body-down speed u.  The fuselage moves north at 50 m/s. -/
def velocity (y z u t : ℝ) : Vec3 :=
  ![50, -(rate t * z) * Real.cos (angle t) - (rate t * y + u) * Real.sin (angle t),
        -(rate t * z) * Real.sin (angle t) + (rate t * y + u) * Real.cos (angle t)]

theorem position_deriv {z : ℝ → ℝ} {t u : ℝ} (hz : HasDerivAt z u t) (y : ℝ) :
    HasDerivAt (position y z) (velocity y (z t) u t) t := by
  have hr : HasDerivAt (fun s => station y (z s)) ![0, 0, u] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> simp [station] <;> first | exact hasDerivAt_const _ _ | exact hz
  have hp : HasDerivAt (fun s : ℝ => s • (![50, 0, 0] : Vec3)) ![50, 0, 0] t := by
    simpa using (hasDerivAt_id t).smul_const (![50, 0, 0] : Vec3)
  refine (antenna_derivative (A := fun s => roll (angle s)) hp (roll_deriv t) hr).congr_deriv ?_
  ext i
  simp only [predict, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [velocity, roll, station, cross_apply] <;> ring

theorem level_crossing {z : ℝ → ℝ} {u : ℝ} (hz : HasDerivAt z u 2) (h : z 2 = 0) (y : ℝ) :
    HasDerivAt (position y z) ![50, 0, Real.pi / 12 * y + u] 2 := by
  simpa [velocity, angle, rate, h] using position_deriv hz y

def displacement (speed t : ℝ) := speed / 5 * Real.sin (5 * (t - 2))

theorem displacement_deriv (speed t : ℝ) :
    HasDerivAt (displacement speed) (speed * Real.cos (5 * (t - 2))) t := by
  refine ((((hasDerivAt_id t).sub_const 2).const_mul 5).sin.const_mul (speed / 5)).congr_deriv ?_
  simp
  ring

theorem trial (speed y : ℝ) :
    HasDerivAt (position y (displacement speed)) ![50, 0, Real.pi / 12 * y + speed] 2 := by
  refine level_crossing ?_ (by simp [displacement]) y
  simpa using displacement_deriv speed 2

theorem specific_force (φ g : ℝ) :
    roll φ *ᵥ ![0, -g * Real.sin φ, -g * Real.cos φ] + ![0, 0, g] = (0 : Vec3) := by
  ext i
  fin_cases i <;> simp [roll]
  · ring
  · linear_combination -g * Real.sin_sq_add_cos_sq φ

end
end Imu.Wing
