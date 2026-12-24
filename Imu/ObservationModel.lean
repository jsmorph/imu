module

public import Imu.Geometry

@[expose] public section

namespace Imu.Observation
open Imu.Geometry Matrix

noncomputable section

abbrev ErrorVector := Fin 15 → ℝ
abbrev Design := Matrix (Fin 3) (Fin 15) ℝ

def block (d : ErrorVector) (k : Fin 5) : Vec3 :=
  fun i => d ⟨3 * k.val + i.val, by omega⟩

def axisIndex (j : Fin 15) : Fin 3 := ⟨j.val % 3, by omega⟩

def design (R : Mat3) (g b r : Vec3) : Design := fun i j =>
  if j.val < 6 then (if j.val = i.val + 3 then 1 else 0)
  else if j.val < 9 then attitudeBlock R g b r i (axisIndex j)
  else if j.val < 12 then biasBlock R r i (axisIndex j)
  else 0

/-- Multiplying the 3 × 15 observation matrix by an error vector gives the derivative
in the direction of its velocity, local attitude, and gyro bias components. -/
theorem design_mulVec (R : Mat3) (g b r : Vec3) (d : ErrorVector) :
    design R g b r *ᵥ d = linearTerm R g b r (block d 1) (block d 2) (block d 3) := by
  rw [linearTerm_eq_blocks]
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, design, axisIndex, block] <;>
    ring

end
end Imu.Observation
