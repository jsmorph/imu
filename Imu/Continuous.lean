module

public import Imu.ObservationModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! The continuous error solution of a rotating body in a flat, nonrotating frame.

The nominal attitude `R : ℝ → Mat3` has the entrywise derivative `R' = R [u]ₓ` at every time
for an arbitrary body rate `u : ℝ → Vec3`, gravity `g` is constant, the nominal acceleration is
zero, and the gyro and accelerometer bias errors `b` and `c` stay fixed.  The moments
`M_k(t) = ∫₀ᵗ (t - s)^k / k! R(s) ds`, entry by entry, satisfy `M_k(0) = 0`, `M₀' = R`,
`M₁' = M₀`, and `M₂' = M₁`, which follow from the fundamental theorem of calculus after
`M₁` and `M₂` are written with integrals of `R(s)`, `s R(s)`, and `s² R(s)` and polynomials in `t`
outside them.

With `h₀ = R(0) d₀`, the curves

* `h(t) = h₀ - M₀(t) b`,
* `d(t) = R(t)ᵀ h(t)`,
* `v(t) = v₀ + [g]ₓ (t h₀ - M₁(t) b) - M₀(t) c`, and
* `p(t) = p₀ + t v₀ + [g]ₓ ((t²/2) h₀ - M₂(t) b) - M₁(t) c`

take the initial values `p₀`, `v₀`, and `d₀` and satisfy `p' = v`, `v' = [g]ₓ h - R c`, and
`d' = -[u]ₓ d - b`.  The derivatives come from the moments, not from assumed derivatives of the
curves.  `R(0)ᵀ R(0) = 1` gives `d(0) = d₀`, and `Rᵀ R = 1` at every time gives the equation for
`d` and `h = R d`.  For a specific force with `R f = -g` and a rotation that commutes with the cross
product, which `mulVec_cross` derives from `Rᵀ R = 1` and `det R = 1`, the velocity equation is
`v' = -R [f]ₓ d - R c`.  Every differentiable solution with the same initial data equals these
curves, by `unique`, because `R d` has the derivative `-R b` along any solution.  `state`,
`field`, `hasDerivAt_state`, and `state_unique` state the same results for the 15-coordinate
error in the order of `Imu.Observation.block`.

The theorems concern exact real functions.  They say nothing about quadrature of the moments,
the rounding of a covariance, or the validity of the physical model. -/

namespace Imu.Continuous
open Geometry Observation Matrix

noncomputable section

/-- The entries of `A` have the derivatives `D` at `t`. -/
def Rate (A : ℝ → Mat3) (D : Mat3) (t : ℝ) : Prop := ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t

/-- `∫₀ᵗ (t - s)^k / k! R(s) ds`, entry by entry. -/
def moment (R : ℝ → Mat3) (k : ℕ) (t : ℝ) : Mat3 :=
  Matrix.of fun i j => ∫ s in (0:ℝ)..t, (t - s) ^ k / (k.factorial : ℝ) * R s i j

/-- Every moment vanishes at `t = 0`. -/
theorem moment_zero (R : ℝ → Mat3) (k : ℕ) : moment R k 0 = 0 := by
  ext i j; simp [moment]

/-- The fundamental theorem of calculus for a continuous real function. -/
theorem hasDerivAt_integral {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, φ s) (φ t) t :=
  (hφ.integral_hasStrictDerivAt 0 t).hasDerivAt

variable {R : ℝ → Mat3} (hR : ∀ i j, Continuous fun s => R s i j)
include hR

omit hR in
theorem moment0_apply (t : ℝ) (i j : Fin 3) :
    moment R 0 t i j = ∫ s in (0:ℝ)..t, R s i j := by
  simp [moment]

/-- `M₁(t) = t ∫₀ᵗ R - ∫₀ᵗ s R(s) ds`. -/
theorem moment1_apply (t : ℝ) (i j : Fin 3) :
    moment R 1 t i j = t * (∫ s in (0:ℝ)..t, R s i j) - ∫ s in (0:ℝ)..t, s * R s i j := by
  have h1 : IntervalIntegrable (fun s => t * R s i j) MeasureTheory.volume 0 t :=
    (continuous_const.mul (hR i j)).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s => s * R s i j) MeasureTheory.volume 0 t :=
    (continuous_id.mul (hR i j)).intervalIntegrable 0 t
  calc moment R 1 t i j = ∫ s in (0:ℝ)..t, (t * R s i j - s * R s i j) := by
        simp only [moment, Matrix.of_apply, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        exact intervalIntegral.integral_congr fun s _ => by ring
    _ = _ := by rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

/-- `M₂(t) = (t²/2) ∫₀ᵗ R - t ∫₀ᵗ s R(s) ds + (1/2) ∫₀ᵗ s² R(s) ds`. -/
theorem moment2_apply (t : ℝ) (i j : Fin 3) :
    moment R 2 t i j = t ^ 2 / 2 * (∫ s in (0:ℝ)..t, R s i j) -
      t * (∫ s in (0:ℝ)..t, s * R s i j) + 1 / 2 * ∫ s in (0:ℝ)..t, s ^ 2 * R s i j := by
  have h1 : IntervalIntegrable (fun s => t ^ 2 / 2 * R s i j) MeasureTheory.volume 0 t :=
    (continuous_const.mul (hR i j)).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s => t * (s * R s i j)) MeasureTheory.volume 0 t :=
    (continuous_const.mul (continuous_id.mul (hR i j))).intervalIntegrable 0 t
  have h3 : IntervalIntegrable (fun s => 1 / 2 * (s ^ 2 * R s i j)) MeasureTheory.volume 0 t :=
    (continuous_const.mul ((continuous_pow 2).mul (hR i j))).intervalIntegrable 0 t
  calc moment R 2 t i j =
        ∫ s in (0:ℝ)..t, (t ^ 2 / 2 * R s i j - t * (s * R s i j) + 1 / 2 * (s ^ 2 * R s i j)) := by
        simp only [moment, Matrix.of_apply, Nat.factorial_two, Nat.cast_ofNat]
        exact intervalIntegral.integral_congr fun s _ => by ring
    _ = _ := by
        rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]

/-- `M₀' = R`. -/
theorem rate_moment0 (t : ℝ) : Rate (moment R 0) (R t) t := fun i j => by
  have e : (fun s => moment R 0 s i j) = fun s => ∫ x in (0:ℝ)..s, R x i j :=
    funext fun s => moment0_apply s i j
  rw [e]
  exact hasDerivAt_integral (hR i j) t

/-- `M₁' = M₀`. -/
theorem rate_moment1 (t : ℝ) : Rate (moment R 1) (moment R 0 t) t := fun i j => by
  have e : (fun s => moment R 1 s i j) =
      fun s => s * (∫ x in (0:ℝ)..s, R x i j) - ∫ x in (0:ℝ)..s, x * R x i j :=
    funext fun s => moment1_apply hR s i j
  rw [e]
  have := ((hasDerivAt_id t).mul (hasDerivAt_integral (hR i j) t)).sub
    (hasDerivAt_integral (continuous_id.mul (hR i j)) t)
  refine this.congr_deriv (Eq.trans ?_ (moment0_apply t i j).symm)
  simp

/-- `M₂' = M₁`. -/
theorem rate_moment2 (t : ℝ) : Rate (moment R 2) (moment R 1 t) t := fun i j => by
  have e : (fun s => moment R 2 s i j) =
      fun s => s ^ 2 / 2 * (∫ x in (0:ℝ)..s, R x i j) - s * (∫ x in (0:ℝ)..s, x * R x i j) +
        1 / 2 * ∫ x in (0:ℝ)..s, x ^ 2 * R x i j :=
    funext fun s => moment2_apply hR s i j
  rw [e]
  have := ((((hasDerivAt_pow 2 t).div_const 2).mul (hasDerivAt_integral (hR i j) t)).sub
    ((hasDerivAt_id t).mul (hasDerivAt_integral (continuous_id.mul (hR i j)) t))).add
    ((hasDerivAt_integral ((continuous_pow 2).mul (hR i j)) t).const_mul (1 / 2))
  refine this.congr_deriv (Eq.trans ?_ (moment1_apply hR t i j).symm)
  simp
  ring

omit hR

theorem continuous_entries {R : ℝ → Mat3} {D : ℝ → Mat3} (hR : ∀ t, Rate R (D t) t) (i j : Fin 3) :
    Continuous fun s => R s i j :=
  continuous_iff_continuousAt.2 fun t => (hR t i j).continuousAt

/-- Initial position, velocity, and right-local angle errors, with fixed gyro and accelerometer
bias errors. -/
structure Errors where
  p : Vec3
  v : Vec3
  d : Vec3
  b : Vec3
  c : Vec3

variable (R : ℝ → Mat3) (g : Vec3) (e : Errors)

/-- `h(t) = h₀ - M₀(t) b` with `h₀ = R(0) d₀`, the angle error in navigation coordinates. -/
def navAngle (t : ℝ) : Vec3 := R 0 *ᵥ e.d - moment R 0 t *ᵥ e.b

/-- `d(t) = R(t)ᵀ h(t)`, the right-local angle error. -/
def angle (t : ℝ) : Vec3 := (R t)ᵀ *ᵥ navAngle R e t

/-- `v(t) = v₀ + [g]ₓ (t h₀ - M₁(t) b) - M₀(t) c`. -/
def velocity (t : ℝ) : Vec3 :=
  e.v + skew g *ᵥ (t • (R 0 *ᵥ e.d) - moment R 1 t *ᵥ e.b) - moment R 0 t *ᵥ e.c

/-- `p(t) = p₀ + t v₀ + [g]ₓ ((t²/2) h₀ - M₂(t) b) - M₁(t) c`. -/
def position (t : ℝ) : Vec3 :=
  e.p + t • e.v + skew g *ᵥ ((t ^ 2 / 2) • (R 0 *ᵥ e.d) - moment R 2 t *ᵥ e.b) -
    moment R 1 t *ᵥ e.c

variable {R g e}

/-- The initial data, for `R(0)ᵀ R(0) = 1`. -/
theorem initial (hO : (R 0)ᵀ * R 0 = 1) :
    position R g e 0 = e.p ∧ velocity R g e 0 = e.v ∧ angle R e 0 = e.d ∧
      navAngle R e 0 = R 0 *ᵥ e.d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [position, velocity, angle, navAngle, moment_zero, mulVec_mulVec, hO]

theorem rate_const (A : Mat3) (t : ℝ) : Rate (fun _ => A) 0 t := fun _ _ => hasDerivAt_const _ _

theorem hasDerivAt_moment_mulVec {k : ℕ} {D : Mat3} {t : ℝ} (h : Rate (moment R k) D t)
    (x : Vec3) : HasDerivAt (fun s => moment R k s *ᵥ x) (D *ᵥ x) t := by
  simpa using hasDerivAt_mulVec h (hasDerivAt_const t x)

theorem hasDerivAt_skew_mulVec {w : ℝ → Vec3} {w' : Vec3} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => skew g *ᵥ w s) (skew g *ᵥ w') t := by
  simpa using hasDerivAt_mulVec (rate_const (skew g) t) hw

variable (hc : ∀ i j, Continuous fun s => R s i j)
include hc

/-- `h' = -R b`. -/
theorem hasDerivAt_navAngle (t : ℝ) :
    HasDerivAt (navAngle R e) (-(R t *ᵥ e.b)) t := by
  exact (hasDerivAt_moment_mulVec (rate_moment0 hc t) e.b).const_sub (R 0 *ᵥ e.d)

/-- `v' = [g]ₓ h - R c`. -/
theorem hasDerivAt_velocity (t : ℝ) :
    HasDerivAt (velocity R g e) (skew g *ᵥ navAngle R e t - R t *ᵥ e.c) t := by
  have hw : HasDerivAt (fun s : ℝ => s • (R 0 *ᵥ e.d) - moment R 1 s *ᵥ e.b)
      (R 0 *ᵥ e.d - moment R 0 t *ᵥ e.b) t := by
    refine (((hasDerivAt_id t).smul_const (R 0 *ᵥ e.d)).sub
      (hasDerivAt_moment_mulVec (rate_moment1 hc t) e.b)).congr_deriv ?_
    simp
  have := ((hasDerivAt_skew_mulVec (g := g) hw).const_add e.v).sub
    (hasDerivAt_moment_mulVec (rate_moment0 hc t) e.c)
  exact this

/-- `p' = v`. -/
theorem hasDerivAt_position (t : ℝ) :
    HasDerivAt (position R g e) (velocity R g e t) t := by
  have hw : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) • (R 0 *ᵥ e.d) - moment R 2 s *ᵥ e.b)
      (t • (R 0 *ᵥ e.d) - moment R 1 t *ᵥ e.b) t := by
    have := (((hasDerivAt_pow 2 t).div_const 2).smul_const (R 0 *ᵥ e.d)).sub
      (hasDerivAt_moment_mulVec (rate_moment2 hc t) e.b)
    refine this.congr_deriv ?_
    congr 1
    norm_num
  have := ((((hasDerivAt_id t).smul_const e.v).const_add e.p).add
    (hasDerivAt_skew_mulVec (g := g) hw)).sub (hasDerivAt_moment_mulVec (rate_moment1 hc t) e.c)
  refine this.congr_deriv ?_
  simp [velocity]

omit hc

/-- `d' = -[u]ₓ d - b`, for an attitude with `R' = R [u]ₓ` and `Rᵀ R = 1`. -/
theorem hasDerivAt_angle {u : ℝ → Vec3} (hR : ∀ t, Rate R (R t * skew (u t)) t)
    (hO : ∀ t, (R t)ᵀ * R t = 1) (t : ℝ) :
    HasDerivAt (angle R e) (-(skew (u t) *ᵥ angle R e t) - e.b) t := by
  have hT : Rate (fun s => (R s)ᵀ) (R t * skew (u t))ᵀ t := fun i j => hR t j i
  have := hasDerivAt_mulVec hT (hasDerivAt_navAngle (e := e) (continuous_entries hR) t)
  have hb : (R t)ᵀ *ᵥ (R t *ᵥ e.b) = e.b := by rw [mulVec_mulVec, hO t, one_mulVec]
  refine this.congr_deriv ?_
  rw [transpose_mul, skew_transpose, mulVec_neg, hb, Matrix.neg_mul, neg_mulVec,
    ← mulVec_mulVec, sub_eq_add_neg]
  rfl

theorem mul_transpose_self {M : Mat3} (hO : Mᵀ * M = 1) : M * Mᵀ = 1 := mul_eq_one_comm.1 hO

/-- `h = R d` where `Rᵀ R = 1`. -/
theorem navAngle_eq {t : ℝ} (hO : (R t)ᵀ * R t = 1) : navAngle R e t = R t *ᵥ angle R e t := by
  rw [angle, mulVec_mulVec, mul_transpose_self hO, one_mulVec]

/-- A rotation commutes with the cross product: `(M a) × (M b) = adj(M)ᵀ (a × b)` for every
matrix, and `adj(M) = Mᵀ` when `Mᵀ M = 1` and `det M = 1`. -/
theorem mulVec_cross {M : Mat3} (hO : Mᵀ * M = 1) (hdet : M.det = 1) (a b : Vec3) :
    M *ᵥ (a ⨯₃ b) = (M *ᵥ a) ⨯₃ (M *ᵥ b) := by
  have cof : (M *ᵥ a) ⨯₃ (M *ᵥ b) = (adjugate M)ᵀ *ᵥ (a ⨯₃ b) := by
    ext i; fin_cases i <;>
      simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  have adj : adjugate M = Mᵀ := by
    have h := mul_adjugate M
    rw [hdet, one_smul] at h
    calc adjugate M = (Mᵀ * M) * adjugate M := by rw [hO, Matrix.one_mul]
      _ = Mᵀ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  rw [cof, adj, transpose_transpose]

/-- The velocity equation in the form `v' = -R [f]ₓ d - R c`, for a specific force with
`R f = -g` and a rotation that commutes with the cross product. -/
theorem hasDerivAt_velocity_force (hc : ∀ i j, Continuous fun s => R s i j) {t : ℝ}
    (hO : (R t)ᵀ * R t = 1) (hE : ∀ a b, R t *ᵥ (a ⨯₃ b) = (R t *ᵥ a) ⨯₃ (R t *ᵥ b))
    {f : Vec3} (hf : R t *ᵥ f = -g) :
    HasDerivAt (velocity R g e) (-(R t * skew f) *ᵥ angle R e t - R t *ᵥ e.c) t := by
  refine (hasDerivAt_velocity hc t).congr_deriv ?_
  rw [neg_mulVec, ← mulVec_mulVec, skew_mulVec f, hE, hf, navAngle_eq hO, skew_mulVec g]
  congr 1
  ext i; fin_cases i <;> simp [cross_apply]

/-- Two curves with the same derivative everywhere and the same value at `0` are equal. -/
theorem eq_of_hasDerivAt {f g : ℝ → Vec3} {f' : ℝ → Vec3} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (f' t) t) (h0 : f 0 = g 0) : f = g := by
  have hd : ∀ t, HasDerivAt (fun s => f s - g s) 0 t := fun t => by
    exact ((hf t).sub (hg t)).congr_deriv (sub_self _)
  funext t
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [h0, sub_self] at this
  exact sub_eq_zero.1 this

/-- Any differentiable solution of the error equations with the initial data is the proposed
solution. -/
theorem unique {u : ℝ → Vec3} (hR : ∀ t, Rate R (R t * skew (u t)) t)
    (hO : ∀ t, (R t)ᵀ * R t = 1) {p v d : ℝ → Vec3}
    (hp : ∀ t, HasDerivAt p (v t) t)
    (hv : ∀ t, HasDerivAt v (skew g *ᵥ (R t *ᵥ d t) - R t *ᵥ e.c) t)
    (hd : ∀ t, HasDerivAt d (-(skew (u t) *ᵥ d t) - e.b) t)
    (p0 : p 0 = e.p) (v0 : v 0 = e.v) (d0 : d 0 = e.d) :
    p = position R g e ∧ v = velocity R g e ∧ d = angle R e := by
  have hc := continuous_entries hR
  have hk : ∀ t, HasDerivAt (fun s => R s *ᵥ d s) (-(R t *ᵥ e.b)) t := fun t => by
    refine (hasDerivAt_mulVec (hR t) (hd t)).congr_deriv ?_
    rw [← mulVec_mulVec, mulVec_sub, mulVec_neg]
    abel
  have hkn : (fun s => R s *ᵥ d s) = navAngle R e :=
    eq_of_hasDerivAt hk (hasDerivAt_navAngle hc) (by rw [d0, (initial (g := g) (hO 0)).2.2.2])
  have hda : d = angle R e := funext fun t => by
    rw [angle, ← congrFun hkn t, mulVec_mulVec, hO t, one_mulVec]
  have hvv : v = velocity R g e :=
    eq_of_hasDerivAt (f' := fun t => skew g *ᵥ navAngle R e t - R t *ᵥ e.c)
    (fun t => by rw [← congrFun hkn t]; exact hv t) (hasDerivAt_velocity hc)
    (by rw [v0, (initial (g := g) (hO 0)).2.1])
  have hpp : p = position R g e := eq_of_hasDerivAt (f' := velocity R g e)
    (fun t => by rw [← hvv]; exact hp t) (hasDerivAt_position hc)
    (by rw [p0, (initial (g := g) (hO 0)).1])
  exact ⟨hpp, hvv, hda⟩

/-- The error vector with blocks `a₀, …, a₄` in the order of `Imu.Observation.block`. -/
def blocks (a₀ a₁ a₂ a₃ a₄ : Vec3) : ErrorVector := fun i =>
  (![a₀, a₁, a₂, a₃, a₄] ⟨i.val / 3, by omega⟩) ⟨i.val % 3, by omega⟩

theorem block_blocks (a₀ a₁ a₂ a₃ a₄ : Vec3) (k : Fin 5) :
    block (blocks a₀ a₁ a₂ a₃ a₄) k = ![a₀, a₁, a₂, a₃, a₄] k := by
  ext i
  have h1 : (⟨(3 * k.val + i.val) / 3, by omega⟩ : Fin 5) = k := Fin.ext (by simp; omega)
  have h2 : (⟨(3 * k.val + i.val) % 3, by omega⟩ : Fin 3) = i := Fin.ext (by simp)
  simp only [block, blocks, h1, h2]

theorem ext_blocks {x y : ErrorVector} (h : ∀ k, block x k = block y k) : x = y := by
  funext i
  have := congrFun (h ⟨i.val / 3, by omega⟩) ⟨i.val % 3, by omega⟩
  simp only [block] at this
  have e : (⟨3 * (i.val / 3) + i.val % 3, by omega⟩ : Fin 15) = i := by ext; simp; omega
  rwa [e] at this

theorem hasDerivAt_block {x : ℝ → ErrorVector} {x' : ErrorVector} {t : ℝ}
    (h : HasDerivAt x x' t) (k : Fin 5) : HasDerivAt (fun s => block (x s) k) (block x' k) t :=
  hasDerivAt_pi.2 fun _ => hasDerivAt_pi.1 h _

theorem hasDerivAt_of_blocks {x : ℝ → ErrorVector} {x' : ErrorVector} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => block (x s) k) (block x' k) t) : HasDerivAt x x' t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have := hasDerivAt_pi.1 (h ⟨i.val / 3, by omega⟩) ⟨i.val % 3, by omega⟩
  simp only [block] at this
  have e : (⟨3 * (i.val / 3) + i.val % 3, by omega⟩ : Fin 15) = i := by ext; simp; omega
  rwa [e] at this

/-- The proposed solution as one 15-coordinate error. -/
def state (R : ℝ → Mat3) (g : Vec3) (e : Errors) (t : ℝ) : ErrorVector :=
  blocks (position R g e t) (velocity R g e t) (angle R e t) e.b e.c

/-- The errors that an initial 15-coordinate error holds. -/
def errors (x : ErrorVector) : Errors := ⟨block x 0, block x 1, block x 2, block x 3, block x 4⟩

/-- The error equations as a linear field on the 15 coordinates: `p' = v`,
`v' = [g]ₓ (R d) - R c`, `d' = -[u]ₓ d - b`, `b' = 0`, `c' = 0`. -/
def field (R : ℝ → Mat3) (u : ℝ → Vec3) (g : Vec3) (t : ℝ) (x : ErrorVector) : ErrorVector :=
  blocks (block x 1) (skew g *ᵥ (R t *ᵥ block x 2) - R t *ᵥ block x 4)
    (-(skew (u t) *ᵥ block x 2) - block x 3) 0 0

theorem state_zero (hO : (R 0)ᵀ * R 0 = 1) (x : ErrorVector) : state R g (errors x) 0 = x := by
  obtain ⟨hp, hv, hd, -⟩ := initial (g := g) (e := errors x) hO
  refine ext_blocks fun k => ?_
  rw [state, block_blocks]
  fin_cases k
  · exact hp
  · exact hv
  · exact hd
  · rfl
  · rfl

theorem hasDerivAt_state {u : ℝ → Vec3} (hR : ∀ t, Rate R (R t * skew (u t)) t)
    (hO : ∀ t, (R t)ᵀ * R t = 1) (t : ℝ) :
    HasDerivAt (state R g e) (field R u g t (state R g e t)) t := by
  have hc := continuous_entries hR
  refine hasDerivAt_of_blocks fun k => ?_
  simp only [state, field, block_blocks]
  fin_cases k
  · exact hasDerivAt_position hc t
  · refine (hasDerivAt_velocity hc t).congr_deriv ?_
    simp [navAngle_eq (hO t)]
  · exact hasDerivAt_angle hR hO t
  · exact hasDerivAt_const t e.b
  · exact hasDerivAt_const t e.c

/-- Every differentiable solution of the 15-coordinate equations from `x₀` is the proposed
solution. -/
theorem state_unique {u : ℝ → Vec3} (hR : ∀ t, Rate R (R t * skew (u t)) t)
    (hO : ∀ t, (R t)ᵀ * R t = 1) {x : ℝ → ErrorVector}
    (hx : ∀ t, HasDerivAt x (field R u g t (x t)) t) : x = state R g (errors (x 0)) := by
  have hb := fun t k => hasDerivAt_block (hx t) k
  simp only [field, block_blocks] at hb
  have const : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ t, block (x t) k = block (x 0) k := by
    intro k hk t
    have h0 : ∀ s, HasDerivAt (fun s => block (x s) k) 0 s := fun s => by
      rcases hk with rfl | rfl
      · simpa using hb s 3
      · simpa using hb s 4
    exact congrFun (eq_of_hasDerivAt h0 (fun s => hasDerivAt_const s _) rfl) t
  have b3 := const 3 (.inl rfl)
  have b4 := const 4 (.inr rfl)
  obtain ⟨hp, hv, hd⟩ := unique (g := g) (e := errors (x 0)) hR hO
    (p := fun t => block (x t) 0) (v := fun t => block (x t) 1) (d := fun t => block (x t) 2)
    (fun t => by simpa using hb t 0)
    (fun t => by simpa [b4 t, errors] using hb t 1)
    (fun t => by simpa [b3 t, errors] using hb t 2) rfl rfl rfl
  funext t
  refine ext_blocks fun k => ?_
  rw [state, block_blocks]
  fin_cases k
  · exact congrFun hp t
  · exact congrFun hv t
  · exact congrFun hd t
  · exact b3 t
  · exact b4 t

end
end Imu.Continuous
