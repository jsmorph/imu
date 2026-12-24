module

public import Imu.Fusion
public import Imu.Reuse
public import Imu.MotionMaster

@[expose] public section
namespace Imu.Fusion
open LeanExe.Dialect Observation Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem copy_eq {a : Array Float} (h : a.size < 2^64) : copy a = a := by
  have size : a.size.toUInt64.toNat = a.size := UInt64.toNat_ofNat_of_lt' h
  unfold copy
  refine Array.ext (by rw [build_size, size]) fun i h₁ h₂ => ?_
  have hi : i < a.size.toUInt64.toNat := size.symm ▸ h₂
  have eq := build_get (f := fun j => a[j.toNat]!) hi
  rw [UInt64.toNat_ofNat_of_lt' (h₂.trans h), getElem!_pos a i h₂,
    getElem!_pos (LeanExe.build a.size.toUInt64 fun j => a[j.toNat]!) i h₁] at eq
  exact eq

theorem part_eq {a : Array Float} {k n : UInt64} (h : k.toNat + n.toNat ≤ a.size)
    (fit : a.size < 2^64) : part a k n = a.extract k.toNat (k.toNat + n.toNat) := by
  unfold part
  refine Array.ext (by rw [build_size, Array.size_extract]; omega) fun i h₁ h₂ => ?_
  have hi : i < n.toNat := by rw [build_size] at h₁; exact h₁
  have idx : (k + UInt64.ofNat i).toNat = k.toNat + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (hi.trans n.toNat_lt_size),
      Nat.mod_eq_of_lt (show k.toNat + i < 2^64 by omega)]
  have eq := build_get (f := fun j => a[(k+j).toNat]!) hi
  rw [idx, getElem!_pos a _ (show k.toNat + i < a.size by omega),
    getElem!_pos (LeanExe.build n fun j => a[(k+j).toNat]!) i h₁] at eq
  rw [Array.getElem_extract]
  exact eq

def Preserves (out : Change) (x p : Array Float) : Prop :=
  out.stage ≠ 0 → out.state = x ∧ out.prior = p

theorem observe_preserves {x p : Array Float} (hx : x.size < 2^64) (hp : p.size < 2^64)
    (gyro arm z noise : Array Float) (threshold limit : Float) :
    Preserves (observe x p gyro arm z noise threshold limit) x p := by
  simp only [Preserves, observe, applyEstimate, replace]
  split_ifs <;> simp [keep, copy_eq hx, copy_eq hp]

theorem propagate_preserves {x p : Array Float} (hx : x.size < 2^64) (hp : p.size < 2^64)
    (first last : Array Float) (dt limit : Float) :
    Preserves (propagate x p first last dt limit) x p := by
  simp only [Preserves, propagate]
  split_ifs <;> simp [keep, copy_eq hx, copy_eq hp]

theorem scales_fit (p : Array Float) : (scales p).size < 2^64 := by
  rw [scales, build_size]
  decide

def Valid (x p : Array Float) : Prop :=
  x.size = 16 ∧ p.size = 225 ∧ ready x p = true

theorem transport_positive {t p s : Array Float} {l : Float}
    (ok : (Storage.transport t p s l).1 = 0) :
    positive (Storage.transport t p s l).2 15 = true := by
  simp only [Storage.transport, Storage.retain] at ok ⊢
  split_ifs at ok ⊢
  · rename_i hp
    exact hp
  all_goals simp [Storage.fail] at ok

theorem prediction_size {x a b : Array Float} {dt : Float}
    (ok : (Motion.predict x a b dt).1 = 0) :
    (Motion.predict x a b dt).2.1.size = 16 := by
  simp only [Motion.predict, Motion.candidate] at ok ⊢
  split_ifs at ok ⊢
  · rfl
  all_goals simp [Motion.failed] at ok

theorem injection_size {x c : Array Float} (ok : (Motion.inject x c).1 = 0) :
    (Motion.inject x c).2.1.size = 16 := by
  simp only [Motion.inject, Motion.candidate] at ok ⊢
  split_ifs at ok ⊢
  · rfl
  all_goals simp [Motion.failed] at ok

def Advanced (out : Change) (x p first last : Array Float) (dt limit : Float) : Prop :=
  let y := Motion.predict x first last dt
  let T := mat 15 15 y.2.2
  y.1 = 0 ∧ out.state = y.2.1 ∧ Valid out.state out.prior ∧
    (mat 15 15 p).PosDef ∧ Storage.Bounded out.prior (T * mat 15 15 p * Tᵀ) limit

theorem propagate_sound {p : Array Float} (hp : p.size < 2^64)
    (x first last : Array Float) (dt limit : Float)
    (ok : (propagate x p first last dt limit).stage = 0) :
    Advanced (propagate x p first last dt limit) x p first last dt limit := by
  simp only [propagate] at ok ⊢
  split_ifs at ok ⊢
  · rename_i ht hy hb
    rw [beq_iff_eq] at hy hb
    have good := Motion.predict_checked x first last dt
    simp only [Motion.checked, hy] at good
    simp at good
    dsimp only [Advanced]
    have st := Storage.transport_sound hp (scales_fit p) hb
    exact ⟨hy, rfl, ⟨prediction_size hy, st.2.1.1,
      Bool.and_eq_true_iff.mpr ⟨good.1, transport_positive hb⟩⟩, st⟩
  all_goals simp [keep] at ok

theorem v_sizes {out : Result} {v R g b r z p n : Array Float} {threshold : Float}
    (spec : out.spec v R g b r z p n threshold) (acc : out.verdict = 1) :
    out.lower.size = 243 ∧ out.upper.size = 243 := by
  have hs := (spec_accepted_posterior spec acc).1
  unfold Result.spec at spec
  rw [ite_eq_left hs] at spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, checks⟩ := spec
  rcases checks with ⟨_, _, _, e⟩ | ⟨v2, _⟩ | ⟨v0, _⟩
  · exact ⟨e.1, e.2.1⟩
  · rw [v2] at acc; exact absurd acc (by decide)
  · rw [v0] at acc; exact absurd acc (by decide)

def Reset (out : Change) (x b c : Array Float) (P : Covariance) (limit : Float) : Prop :=
  let y := Motion.inject x c
  let T := mat 15 15 y.2.2
  y.1 = 0 ∧ out.state = y.2.1 ∧ Valid out.state out.prior ∧
    Storage.Bounded out.prior (T * mat 15 15 b * Tᵀ) limit ∧
    (mat 15 15 out.prior - T * P * Tᵀ).PosSemidef

theorem replace_sound {b s : Array Float} {P : Covariance} {limit : Float}
    (fit : s.size < 2^64) (bd : Storage.Bounded b P limit)
    (x p c : Array Float) (lo hi : Float)
    (ok : (replace x p s c b lo hi limit).stage = 0) :
    Reset (replace x p s c b lo hi limit) x b c P limit ∧
    (replace x p s c b lo hi limit).lo = lo ∧ (replace x p s c b lo hi limit).hi = hi := by
  simp only [replace] at ok ⊢
  split_ifs at ok ⊢
  · rename_i hy hb
    rw [beq_iff_eq] at hy hb
    have good := Motion.inject_checked x c
    simp only [Motion.checked, hy] at good
    simp at good
    have sz : b.size = 225 := bd.1.1
    have st := Storage.transport_sound (by rw [sz]; decide) fit hb
    have post := Storage.reuse bd fit hb
    dsimp only [Reset]
    exact ⟨⟨hy, rfl, ⟨injection_size hy, st.2.1.1,
      Bool.and_eq_true_iff.mpr ⟨good.1, transport_positive hb⟩⟩, st.2, post.2⟩, rfl, rfl⟩
  all_goals simp [keep] at ok

def Applied (out : Change) (x p : Array Float) (a : Result) (P : Covariance)
    (limit : Float) : Prop :=
  out.lo = a.lo ∧ out.hi = a.hi ∧
    ∃ c b, Storage.correction (a.lower.extract 0 18) (a.upper.extract 0 18) (scales p) limit = (0, c) ∧
      Storage.covariance (a.lower.extract 18 243) (a.upper.extract 18 243) (scales p) limit = (0, b) ∧
      Storage.Accurate c (a.lower.extract 0 18) (a.upper.extract 0 18) (scales p) limit ∧
      Storage.Bounded b P limit ∧ Reset out x b c P limit

theorem corrected_part {a : Array Float} (sz : a.size = 243) :
    part a 0 18 = a.extract 0 18 :=
  part_eq (by rw [sz]; decide) (by rw [sz]; decide)

theorem covariance_part {a : Array Float} (sz : a.size = 243) :
    part a 18 225 = a.extract 18 243 :=
  part_eq (by rw [sz]; decide) (by rw [sz]; decide)

theorem apply_sound {a : Result} {v R g b r z p n : Array Float} {threshold : Float}
    (spec : a.spec v R g b r z p n threshold) (acc : a.verdict = 1)
    (x : Array Float) (limit : Float) (ok : (applyEstimate x p a limit).stage = 0) :
    Applied (applyEstimate x p a limit) x p a (posterior R g b r p n) limit := by
  obtain ⟨hl, hu⟩ := v_sizes spec acc
  simp only [applyEstimate, corrected_part hl, corrected_part hu, covariance_part hl,
    covariance_part hu] at ok ⊢
  split_ifs at ok ⊢
  · rename_i hc hb
    rw [beq_iff_eq] at hc hb
    have ac := Storage.correction_sound (scales_fit p) hc
    have bd := Storage.posterior_words spec acc (scales_fit p) hb
    obtain ⟨res, lo, hi⟩ := replace_sound (scales_fit p) bd x p _ a.lo a.hi ok
    exact ⟨lo, hi, _, _, Prod.ext hc rfl, Prod.ext hb rfl, ac, bd, res⟩
  all_goals simp [keep] at ok

def Observed (out : Change) (x p g r z n : Array Float) (threshold limit : Float) : Prop :=
  let v := part x 3 3
  let R := Motion.rotation x
  let b := part x 10 3
  let a := velocity v R g b r z p n threshold
  a.spec v R g b r z p n threshold ∧ a.verdict = 1 ∧
    Applied out x p a (posterior R g b r p n) limit

def Inputs (p g r z n : Array Float) : Prop :=
  p.size < 2^64 ∧ g.size < 2^64 ∧ r.size < 2^64 ∧ z.size < 2^64 ∧ n.size < 2^64

theorem observe_sound {p g r z n : Array Float} (fit : Inputs p g r z n)
    (x : Array Float) (threshold limit : Float)
    (ok : (observe x p g r z n threshold limit).stage = 0) :
    Observed (observe x p g r z n threshold limit) x p g r z n threshold limit := by
  obtain ⟨hp, hg, hr, hz, hn⟩ := fit
  have fits : Fits (part x 3 3) (Motion.rotation x) g (part x 10 3) r z p n := by
    refine ⟨?_, ?_, hg, ?_, hr, hz, hp, hn⟩
    · rw [part, build_size]; decide
    · unfold Motion.rotation
      split <;> simp [Motion.matrix]
    · rw [part, build_size]; decide
  have spec := velocity_sound threshold fits
  simp only [observe] at ok ⊢
  split_ifs at ok ⊢
  · rename_i _ _ ha
    rw [beq_iff_eq] at ha
    exact ⟨spec, ha, apply_sound spec ha x limit ok⟩
  all_goals simp [keep] at ok

end Imu.Fusion
