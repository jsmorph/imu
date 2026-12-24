module

public import Imu.ObservationModel

@[expose] public section
namespace Imu.Dynamics
open Geometry Observation Matrix

noncomputable section

abbrev Rate (A : ℝ → Mat3) (D : Mat3) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t

theorem product_rate {A B : ℝ → Mat3} {a b : Mat3} {t : ℝ}
    (ha : Rate A a t) (hb : Rate B b t) :
    Rate (fun s => A s * B s) (a * B t + A t * b) t := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (ha i k).mul (hb k j)
  refine h.congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

def relativeRate (E : Mat3) (u δg : Vec3) : Mat3 := E * skew (u - δg) - skew u * E

/-- Body rates of the estimated and true attitudes differ by the gyro bias error.
The relative attitude is the transpose of the estimate times the true attitude. -/
theorem relative_rate {R A : ℝ → Mat3} {u δg : Vec3} {t : ℝ}
    (hr : Rate R (R t * skew u) t) (ha : Rate A (A t * skew (u - δg)) t) :
    Rate (fun s => (R s)ᵀ * A s) (relativeRate ((R t)ᵀ * A t) u δg) t := by
  have ht : Rate (fun s => (R s)ᵀ) (R t * skew u)ᵀ t := fun i j => hr j i
  have h := product_rate ht ha
  simp only [transpose_mul, skew_transpose, Matrix.neg_mul, Matrix.mul_assoc] at h
  simpa only [relativeRate, Matrix.mul_assoc, sub_eq_add_neg, add_comm] using h

theorem commutator (x y z : Vec3) :
    skew x * skew y - skew y * skew x - skew z = skew (-(skew y *ᵥ x) - z) := by
  rw [skew_mulVec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, cross_apply] <;> ring

/-- Linearization of the relative rotation rate at zero right-local error. -/
theorem attitude_variation {E : ℝ → Mat3} {d : Vec3} (e0 : E 0 = 1)
    (he : Rate E (skew d) 0) (u dg : Vec3) :
    Rate (fun s => relativeRate (E s) u (s • dg)) (skew (-(skew u *ᵥ d) - dg)) 0 := by
  have hu : Rate (fun s => skew (u - s • dg)) (-skew dg) 0 := by
    intro i j
    have eq : (fun s : ℝ => skew (u - s • dg) i j) =
        fun s => skew u i j - s * skew dg i j := by
      funext s
      fin_cases i <;> fin_cases j <;> simp [skew] <;> ring
    rw [eq]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (skew dg i j)).const_sub (skew u i j)
  have hc : Rate (fun _ => skew u) 0 0 := fun i j => hasDerivAt_const _ _
  intro i j
  have h := (product_rate he hu i j).sub (product_rate hc he i j)
  refine h.congr_deriv ?_
  rw [← commutator, ← Matrix.sub_apply, e0]
  simp only [zero_smul, sub_zero, Matrix.one_mul, Matrix.zero_mul, zero_add]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  ring

/-- Linearization of acceleration with constant gravity and a body accelerometer bias. -/
theorem velocity_variation {A : ℝ → Mat3} {R : Mat3} {d : Vec3} (a0 : A 0 = R)
    (ha : Rate A (R * skew d) 0) (f da g : Vec3) :
    HasDerivAt (fun s : ℝ => A s *ᵥ (f - s • da) + g)
      (-(R * skew f) *ᵥ d - R *ᵥ da) 0 := by
  have hf : HasDerivAt (fun s : ℝ => f - s • da) (-da) 0 := by
    simpa [sub_eq_add_neg] using hasDerivAt_affine f (-da) 0
  have h := (hasDerivAt_mulVec ha hf).add_const g
  refine h.congr_deriv ?_
  rw [a0, zero_smul, sub_zero, ← mulVec_mulVec, skew_mulVec, cross_eq_neg_skew_mulVec,
    mulVec_neg, mulVec_neg, neg_mulVec, ← mulVec_mulVec, sub_eq_add_neg]

def generator (R : Mat3) (u f : Vec3) : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j =>
    if i.val < 3 then (if j.val = i.val + 3 then 1 else 0)
    else if i.val < 6 then
      if 6 ≤ j.val ∧ j.val < 9 then -(R * skew f) (axisIndex i) (axisIndex j)
      else if 12 ≤ j.val then -R (axisIndex i) (axisIndex j)
      else 0
    else if i.val < 9 then
      if 6 ≤ j.val ∧ j.val < 9 then -skew u (axisIndex i) (axisIndex j)
      else if j.val = i.val + 3 then -1 else 0
    else 0

/-- The five blocks of the flat-frame linearization, in the order used for covariance. -/
theorem generator_blocks (R : Mat3) (u f : Vec3) (d : ErrorVector) :
    let y := generator R u f *ᵥ d
    block y 0 = block d 1 ∧
    block y 1 = -(R * skew f) *ᵥ block d 2 - R *ᵥ block d 4 ∧
    block y 2 = -(skew u *ᵥ block d 2) - block d 3 ∧
    block y 3 = 0 ∧ block y 4 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [block, mulVec, dotProduct, Fin.sum_univ_succ, generator, axisIndex] <;> ring

end
end Imu.Dynamics
