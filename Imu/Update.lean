module

public import Imu.Elimination
public import Demos.Gate.EliminationProof

@[expose] public section

/-! One GNSS velocity observation of the 15-coordinate error state: position, velocity,
right-local attitude, gyro bias, and accelerometer bias, three coordinates each.

The real update takes an observation matrix `H` with three rows, a prior covariance `P`, a
symmetric measurement noise `V`, and an innovation `e = z - h`, with `C = P Hᵀ` and `S = H C + V`.
`solve` places interval enclosures of `S`, `C`, `P`, and `e` in the 18 × 18 joint matrix
`[[S, Cᵀ], [C, P]]` and the right side `[-e; 0]` and runs three pivots of
`Library.Numerics.LinearAlgebra.Symmetric.reduceBlock`.  Its accumulator encloses `eᵀ S⁻¹ e`,
entry `i + 3` of its right side encloses entry `i` of the correction `K e`, and entry
`(i + 3) · 18 + (j + 3)` of its matrix encloses entry `(i, j)` of the pre-reset covariance
`P - K Cᵀ`, where `K S = C`. -/

namespace Imu.Update
open Matrix
open Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Symmetric (Mat Elim reduceBlock gain schur)
open Demos.Gate.Model (elimA elimR quad mahalanobis)

noncomputable section

/-- The cross covariance `C = P Hᵀ`. -/
def crossCov (H : Mat 3 15) (P : Mat 15 15) : Mat 15 3 := P * Hᵀ

/-- The innovation covariance `S = H C + V`. -/
def innovCov (H : Mat 3 15) (P : Mat 15 15) (V : Mat 3 3) : Mat 3 3 := H * crossCov H P + V

/-- The joint matrix of the observation as a function of natural indices. -/
abbrev jointOf (H : Mat 3 15) (P : Mat 15 15) (V : Mat 3 3) : ℕ → ℕ → ℝ :=
  Elimination.joint (innovCov H P V) (crossCov H P) P

theorem innovCov_symm {H : Mat 3 15} {P : Mat 15 15} {V : Mat 3 3} (hP : Pᵀ = P)
    (hV : Vᵀ = V) : (innovCov H P V)ᵀ = innovCov H P V := by
  rw [innovCov, crossCov, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP,
    hV, Matrix.mul_assoc]

/-- Three positive pivots of the joint matrix of a symmetric prior and noise give a positive
definite `S`, a gain with `K S = C`, the distance `eᵀ S⁻¹ e` in the accumulator, the correction
`K e` in the trailing right side, and the pre-reset covariance `P - K Cᵀ` in the trailing block,
which equals the Joseph form. -/
theorem update_pivots {H : Mat 3 15} {P : Mat 15 15} {V : Mat 3 3} (hP : Pᵀ = P)
    (hV : Vᵀ = V) (hp : ∀ k < 3, 0 < elimA (jointOf H P V) k k k) (e : Fin 3 → ℝ) :
    let C := crossCov H P
    let S := innovCov H P V
    let K := gain C S
    S.PosDef ∧ K * S = C ∧
      quad (jointOf H P V) (Elimination.rhs e) 3 = mahalanobis S e ∧
      (∀ i : Fin 15, elimR (jointOf H P V) (Elimination.rhs e) 3 (i.val + 3) = (K *ᵥ e) i) ∧
      (∀ i j : Fin 15, elimA (jointOf H P V) 3 (i.val + 3) (j.val + 3) = (P - K * Cᵀ) i j) ∧
      P - K * Cᵀ = (1 - K * H) * P * (1 - K * H)ᵀ + K * V * Kᵀ := by
  intro C S K
  obtain ⟨hpd, hK, hq, hr, ha⟩ := Elimination.pivots_update (innovCov_symm hP hV) hP hp e
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  refine ⟨hpd, hK, hq, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [Nat.add_comm]
    exact hr i
  · rw [Nat.add_comm i.val, Nat.add_comm j.val]
    exact ha i j
  · exact Elimination.schur_joseph H P V hP hu

/-- For a symmetric prior and a noise with nonnegative quadratic forms and a positive definite `S`,
which `update_pivots` and `solve_sound` derive from accepted pivots, the pre-reset covariance has a
nonnegative quadratic form. -/
theorem update_nonneg {H : Mat 3 15} {P : Mat 15 15} {V : Mat 3 3} (hP : Pᵀ = P)
    (hP0 : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x)) (hV0 : ∀ y, 0 ≤ y ⬝ᵥ (V *ᵥ y))
    (hS : (innovCov H P V).PosDef) (x : Fin 15 → ℝ) :
    0 ≤ x ⬝ᵥ ((P - gain (crossCov H P) (innovCov H P V) * (crossCov H P)ᵀ) *ᵥ x) :=
  Elimination.schur_nonneg H P V hP hP0 hV0 (isUnit_iff_ne_zero.mpr hS.det_pos.ne') x

/-- The observation matrix of the velocity coordinates 3, 4, and 5 alone, which the GNSS velocity
observation has for a zero lever arm. -/
def velocityH : Mat 3 15 := Matrix.of fun l j => if j.val = l.val + 3 then 1 else 0

/-- With `velocityH`, `C` holds the velocity columns of `P`, including their position, attitude,
and bias rows. -/
theorem crossCov_velocity (P : Mat 15 15) (i : Fin 15) (l : Fin 3) :
    crossCov velocityH P i l = P i ⟨l.val + 3, by omega⟩ := by
  rw [crossCov, Matrix.mul_apply, Finset.sum_eq_single ⟨l.val + 3, by omega⟩]
  · simp [velocityH]
  · intro j _ hj
    have : j.val ≠ l.val + 3 := fun h => hj (Fin.ext h)
    simp [velocityH, this]
  · simp

/-- With `velocityH`, `S` is the velocity block of `P` plus `V`. -/
theorem innovCov_velocity (P : Mat 15 15) (V : Mat 3 3) (a b : Fin 3) :
    innovCov velocityH P V a b = P ⟨a.val + 3, by omega⟩ ⟨b.val + 3, by omega⟩ + V a b := by
  rw [innovCov, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨a.val + 3, by omega⟩]
  · rw [crossCov_velocity]
    simp [velocityH]
  · intro j _ hj
    have : j.val ≠ a.val + 3 := fun h => hj (Fin.ext h)
    simp [velocityH, this]
  · simp

end

/-! ### The interval elimination -/

/-- Three pivots of the 18 × 18 joint interval matrix of `s` (3 × 3), `c` (15 × 3), and `p`
(15 × 15), each in row-major order, with the right side `[-e; 0]` of `e` (3). -/
def solve (s c p e : Array Interval) : Elim :=
  let a := LeanExe.build 324 fun t =>
    let i := t / 18
    let j := t % 18
    if i < 3 then
      if j < 3 then s[(3 * i + j).toNat]! else c[(3 * (j - 3) + i).toNat]!
    else if j < 3 then c[(3 * (i - 3) + j).toNat]!
    else p[(15 * (i - 3) + (j - 3)).toNat]!
  let r := LeanExe.build 18 fun i => if i < 3 then neg e[i.toNat]! else point 0.0
  reduceBlock 18 3 ⟨0, a, r, point 0.0⟩

theorem encloses_zero : Encloses (point 0.0) 0 := by
  intro _
  have hf := zero_lit_value
  have hp : point 0.0 = ⟨0, 0.0, 0.0⟩ := by
    unfold point
    rw [ite_eq_left ((finite_iff _).mpr hf.1)]
  rw [hp]
  exact ⟨rfl, hf.1, hf.1, hf.2.le, hf.2.ge⟩

private theorem toNat_of_lt {t : ℕ} (ht : t < 324) : (UInt64.ofNat t).toNat = t :=
  Demos.Gate.ofNat_toNat (by omega)

private theorem lt3_iff_div {t : ℕ} (ht : t < 324) : UInt64.ofNat t / 18 < 3 ↔ t / 18 < 3 := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, toNat_of_lt ht, UInt64.reduceToNat]

private theorem lt3_iff_mod {t : ℕ} (ht : t < 324) : UInt64.ofNat t % 18 < 3 ↔ t % 18 < 3 := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, toNat_of_lt ht, UInt64.reduceToNat]

private theorem index_ss {t : ℕ} (ht : t < 324) :
    (3 * (UInt64.ofNat t / 18) + UInt64.ofNat t % 18).toNat = 3 * (t / 18) + t % 18 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    toNat_of_lt ht, UInt64.reduceToNat]
  omega

private theorem index_sc {t : ℕ} (ht : t < 324) (h : 3 ≤ t % 18) :
    (3 * (UInt64.ofNat t % 18 - 3) + UInt64.ofNat t / 18).toNat = 3 * (t % 18 - 3) + t / 18 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub, UInt64.toNat_div,
    UInt64.toNat_mod, toNat_of_lt ht, UInt64.reduceToNat]
  omega

private theorem index_cs {t : ℕ} (ht : t < 324) (h : 3 ≤ t / 18) :
    (3 * (UInt64.ofNat t / 18 - 3) + UInt64.ofNat t % 18).toNat = 3 * (t / 18 - 3) + t % 18 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub, UInt64.toNat_div,
    UInt64.toNat_mod, toNat_of_lt ht, UInt64.reduceToNat]
  omega

private theorem index_pp {t : ℕ} (ht : t < 324) (h1 : 3 ≤ t / 18) (h2 : 3 ≤ t % 18) :
    (15 * (UInt64.ofNat t / 18 - 3) + (UInt64.ofNat t % 18 - 3)).toNat =
      15 * (t / 18 - 3) + (t % 18 - 3) := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub, UInt64.toNat_div,
    UInt64.toNat_mod, toNat_of_lt ht, UInt64.reduceToNat]
  omega

/-- An accepted `solve` keeps the invariant of `Demos.Gate.reduceBlock_inv` for the real joint
matrix of `S`, `C`, and `P` and the right side `[-ε; 0]`. -/
theorem solve_inv {s c p e : Array Interval} {S : Mat 3 3} {C : Mat 15 3} {P : Mat 15 15}
    {ε : Fin 3 → ℝ}
    (es : ∀ i j : Fin 3, Encloses s[3 * i.val + j.val]! (S i j))
    (ec : ∀ (i : Fin 15) (j : Fin 3), Encloses c[3 * i.val + j.val]! (C i j))
    (ep : ∀ i j : Fin 15, Encloses p[15 * i.val + j.val]! (P i j))
    (ee : ∀ i : Fin 3, Encloses e[i.val]! (ε i)) :
    Demos.Gate.ElimInv (Elimination.joint S C P) (Elimination.rhs ε) 18 3 (solve s c p e) := by
  unfold solve
  apply Demos.Gate.reduceBlock_inv
  intro _
  refine ⟨by rw [LeanExe.Dialect.build_size]; rfl, by rw [LeanExe.Dialect.build_size],
    ?_, ?_, encloses_zero, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · intro t ht
    change t < 324 at ht
    rw [LeanExe.Dialect.build_get (show t < (324 : UInt64).toNat from ht)]
    simp only [Demos.Gate.Model.elimA]
    have hi : t / 18 < 18 := by omega
    have hj : t % 18 < 18 := Nat.mod_lt _ (by omega)
    by_cases h1 : t / 18 < 3 <;> by_cases h2 : t % 18 < 3
    · rw [ite_eq_left ((lt3_iff_div ht).mpr h1), ite_eq_left ((lt3_iff_mod ht).mpr h2), index_ss ht]
      simpa [Elimination.joint, h1, h2] using es ⟨t / 18, h1⟩ ⟨t % 18, h2⟩
    · rw [ite_eq_left ((lt3_iff_div ht).mpr h1), ite_eq_right (mt (lt3_iff_mod ht).mp h2),
        index_sc ht (by omega)]
      simpa [Elimination.joint, h1, h2, show t % 18 - 3 < 15 by omega] using
        ec ⟨t % 18 - 3, by omega⟩ ⟨t / 18, h1⟩
    · rw [ite_eq_right (mt (lt3_iff_div ht).mp h1), ite_eq_left ((lt3_iff_mod ht).mpr h2),
        index_cs ht (by omega)]
      simpa [Elimination.joint, h1, h2, show t / 18 - 3 < 15 by omega] using
        ec ⟨t / 18 - 3, by omega⟩ ⟨t % 18, h2⟩
    · rw [ite_eq_right (mt (lt3_iff_div ht).mp h1), ite_eq_right (mt (lt3_iff_mod ht).mp h2),
        index_pp ht (by omega) (by omega)]
      simpa [Elimination.joint, h1, h2, show t / 18 - 3 < 15 by omega,
        show t % 18 - 3 < 15 by omega] using ep ⟨t / 18 - 3, by omega⟩ ⟨t % 18 - 3, by omega⟩
  · intro i hi
    change i < 18 at hi
    rw [LeanExe.Dialect.build_get (show i < (18 : UInt64).toNat from hi)]
    simp only [Demos.Gate.Model.elimR, Elimination.rhs]
    have hT : (UInt64.ofNat i).toNat = i := Demos.Gate.ofNat_toNat (by omega)
    by_cases h : i < 3
    · rw [ite_eq_left (by simpa only [UInt64.lt_iff_toNat_lt, hT, UInt64.reduceToNat] using h), hT,
        dite_eq_left h]
      exact encloses_neg (ee ⟨i, h⟩)
    · rw [ite_eq_right (by simpa only [UInt64.lt_iff_toNat_lt, hT, UInt64.reduceToNat] using h),
        dite_eq_right h]
      exact encloses_zero

/-- Soundness of `solve`.  Let every interval of `s`, `c`, `p`, and `e` enclose the entry of the
real `S`, `C`, `P`, and `ε` at its row-major index, with `S` and `P` symmetric.  When
`(solve s c p e).status = 0`, the three pivot intervals had status 0 and a positive lower end, and
then `S` is positive definite and `gain C S * S = C`.  The accumulator, entry `i + 3` of the right
side, and entry `(i + 3) · 18 + (j + 3)` of the matrix each enclose their real value in the sense
of `Encloses`: when that interval's status is 0, its finite ends bound `εᵀ S⁻¹ ε`, entry `i` of
`gain C S *ᵥ ε`, or entry `(i, j)` of `schur P C S = P - gain C S * Cᵀ`, and a nonzero status
states nothing. -/
theorem solve_sound {s c p e : Array Interval} {S : Mat 3 3} {C : Mat 15 3} {P : Mat 15 15}
    {ε : Fin 3 → ℝ}
    (es : ∀ i j : Fin 3, Encloses s[3 * i.val + j.val]! (S i j))
    (ec : ∀ (i : Fin 15) (j : Fin 3), Encloses c[3 * i.val + j.val]! (C i j))
    (ep : ∀ i j : Fin 15, Encloses p[15 * i.val + j.val]! (P i j))
    (ee : ∀ i : Fin 3, Encloses e[i.val]! (ε i))
    (hS : Sᵀ = S) (hP : Pᵀ = P) (ok : (solve s c p e).status = 0) :
    S.PosDef ∧ gain C S * S = C ∧
      Encloses (solve s c p e).acc (mahalanobis S ε) ∧
      (∀ i : Fin 15, Encloses (solve s c p e).r[i.val + 3]! ((gain C S *ᵥ ε) i)) ∧
      ∀ i j : Fin 15,
        Encloses (solve s c p e).a[(i.val + 3) * 18 + (j.val + 3)]! (schur P C S i j) := by
  obtain ⟨-, -, ha, hr, hacc, hpiv⟩ := solve_inv es ec ep ee ok
  obtain ⟨hpd, hK, hq, hrr, haa⟩ := Elimination.pivots_update hS hP hpiv ε
  refine ⟨hpd, hK, hq ▸ hacc, fun i => ?_, fun i j => ?_⟩
  · have h := hr (i.val + 3) (by omega)
    have v : elimR (Elimination.joint S C P) (Elimination.rhs ε) 3 (i.val + 3) =
        (gain C S *ᵥ ε) i := by
      rw [Nat.add_comm]
      exact hrr i
    rwa [v] at h
  · have h := ha ((i.val + 3) * 18 + (j.val + 3)) (by omega)
    have v : elimA (Elimination.joint S C P) 3 (((i.val + 3) * 18 + (j.val + 3)) / 18)
        (((i.val + 3) * 18 + (j.val + 3)) % 18) = schur P C S i j := by
      rw [show ((i.val + 3) * 18 + (j.val + 3)) / 18 = 3 + i.val by omega,
        show ((i.val + 3) * 18 + (j.val + 3)) % 18 = 3 + j.val by omega]
      exact haa i j
    rwa [v] at h

/-- `solve_sound` for an observation with `C = P Hᵀ` and `S = H C + V`, a symmetric prior, and a
symmetric noise: the accepted elimination gives the conclusions of `solve_sound`, and the
pre-reset covariance that it encloses is the Joseph form. -/
theorem solve_observation {s c p e : Array Interval} {H : Mat 3 15} {P : Mat 15 15}
    {V : Mat 3 3} {ε : Fin 3 → ℝ}
    (es : ∀ i j : Fin 3, Encloses s[3 * i.val + j.val]! (innovCov H P V i j))
    (ec : ∀ (i : Fin 15) (j : Fin 3), Encloses c[3 * i.val + j.val]! (crossCov H P i j))
    (ep : ∀ i j : Fin 15, Encloses p[15 * i.val + j.val]! (P i j))
    (ee : ∀ i : Fin 3, Encloses e[i.val]! (ε i))
    (hP : Pᵀ = P) (hV : Vᵀ = V) (ok : (solve s c p e).status = 0) :
    let C := crossCov H P
    let S := innovCov H P V
    let K := gain C S
    S.PosDef ∧ K * S = C ∧
      Encloses (solve s c p e).acc (mahalanobis S ε) ∧
      (∀ i : Fin 15, Encloses (solve s c p e).r[i.val + 3]! ((K *ᵥ ε) i)) ∧
      (∀ i j : Fin 15,
        Encloses (solve s c p e).a[(i.val + 3) * 18 + (j.val + 3)]! ((P - K * Cᵀ) i j)) ∧
      P - K * Cᵀ = (1 - K * H) * P * (1 - K * H)ᵀ + K * V * Kᵀ := by
  intro C S K
  obtain ⟨hpd, hK, hacc, hr, ha⟩ := solve_sound es ec ep ee (innovCov_symm hP hV) hP ok
  exact ⟨hpd, hK, hacc, hr, ha,
    Elimination.schur_joseph H P V hP (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')⟩

end Imu.Update
