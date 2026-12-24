module

public import Imu.ObservationProof
public import Imu.Readout

@[expose] public section

namespace Imu
open Geometry Observation LeanExe.Dialect Matrix
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open CodeLib.IEEE64 (Finite)
open LeanExe.ProofKit

set_option exponentiation.threshold 4096

abbrev Covariance := Matrix (Fin 15) (Fin 15) ℝ

def Result.empty (r : Result) := r.lower.size = 0 ∧ r.upper.size = 0

def Result.bounds (r : Result) (i : ℕ) (x : ℝ) :=
  Contains ⟨0, r.lower[i]!, r.upper[i]!⟩ x

def Result.estimates (r : Result) (v : Vec3) (d : ErrorVector) (P : Covariance) :=
  r.lower.size = 243 ∧ r.upper.size = 243 ∧
  (∀ i : Fin 15, r.bounds i.val (d i)) ∧
  (∀ i : Fin 3, r.bounds (15 + i.val) ((v + block d 1) i)) ∧
  (∀ i j : Fin 15, r.bounds (18 + (15 * i.val + j.val)) (P i j))

/-- A successful calculation encloses the distance.  Only an interval below or touching
the threshold at its upper endpoint permits the caller to use the estimates. -/
def Result.checked (r : Result) (g q : ℝ) (v : Vec3) (d : ErrorVector) (P : Covariance) :=
  Contains ⟨0, r.lo, r.hi⟩ q ∧
  ((r.verdict = 1 ∧ realOf r.hi ≤ g ∧ q ≤ g ∧ r.estimates v d P) ∨
   (r.verdict = 2 ∧ g < realOf r.lo ∧ g < q ∧ r.empty) ∨
   (r.verdict = 0 ∧ realOf r.lo ≤ g ∧ g < realOf r.hi ∧ r.empty))

theorem withhold_empty (s t : UInt64) (l h : Float) : (withhold s t l h).empty := by
  simp [withhold, Result.empty, build_size]

private theorem read_back {a : Array Interval} (ok : complete a = true)
    {i : ℕ} (hi : i < 243) {x : ℝ} (h : Encloses a[i]! x) (lo up : Float) :
    Result.bounds ⟨0, 1, lo, up, LeanExe.build 243 fun t => a[t.toNat]!.lo,
      LeanExe.build 243 fun t => a[t.toNat]!.hi⟩ i x := by
  have hi' : i < (243 : UInt64).toNat := hi
  have idx := UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega)
  have st := loop_and_iff.mp ok i hi'
  rw [idx, beq_iff_eq] at st
  unfold Result.bounds
  simp only [build_get hi', idx]
  exact ⟨rfl, (h st).2⟩

private theorem dx_idx : ∀ i : Fin 15,
    (i.val.toUInt64 + 3).toNat = i.val + 3 ∧ i.val.toUInt64 < 15 := by decide +kernel

private theorem vel_idx : ∀ i : Fin 3,
    ¬ (15 + i.val).toUInt64 < 15 ∧ (15 + i.val).toUInt64 < 18 ∧
    ((15 + i.val).toUInt64 - 15).toNat = i.val ∧
    ((15 + i.val).toUInt64 - 9).toNat = (3 + i.val) + 3 := by decide +kernel

private theorem cov_idx : ∀ i j : Fin 15,
    let a := (18 + (15 * i.val + j.val)).toUInt64
    let r := (a - 18) / 15 + 3
    let c := (a - 18) % 15 + 3
    ¬ a < 15 ∧ ¬ a < 18 ∧
    (r * 18 + c).toNat = (i.val + 3) * 18 + (j.val + 3) ∧
    (c * 18 + r).toNat = (j.val + 3) * 18 + (i.val + 3) := by decide +kernel

theorem release_sound {e : Elim} {d : ErrorVector} {P : Covariance} (v : Array Float)
    (hd : ∀ i : Fin 15, Encloses e.r[i.val + 3]! (d i))
    (hp : ∀ i j : Fin 15, Encloses e.a[(i.val + 3) * 18 + (j.val + 3)]! (P i j))
    (hs : Pᵀ = P) (lo hi : Float) (ok : (release v e lo hi).status = 0) :
    (release v e lo hi).verdict = 1 ∧ (release v e lo hi).lo = lo ∧
    (release v e lo hi).hi = hi ∧ (release v e lo hi).estimates (vec v) d P := by
  unfold release at ok ⊢
  simp only at ok ⊢
  split
  next h =>
    refine ⟨rfl, rfl, rfl, by simp [build_size], by simp [build_size], ?_, ?_, ?_⟩
    · intro i
      refine read_back h (by omega) ?_ lo hi
      unfold extract
      rw [build_get (show i.val < (243 : UInt64).toNat by change i.val < 243; omega),
        ite_eq_left (dx_idx i).2, (dx_idx i).1]
      exact hd i
    · intro i
      refine read_back h (by omega) ?_ lo hi
      obtain ⟨h1, h2, h3, h4⟩ := vel_idx i
      unfold extract
      rw [build_get (show 15 + i.val < (243 : UInt64).toNat by change 15 + i.val < 243; omega),
        ite_eq_right h1, ite_eq_left h2, h3, h4]
      exact encloses_add (binary64_laws.pt _) (hd ⟨3 + i.val, by omega⟩)
    · intro i j
      have lt : 18 + (15 * i.val + j.val) < 243 := by omega
      refine read_back h lt ?_ lo hi
      obtain ⟨h1, h2, h3, h4⟩ := cov_idx i j
      unfold extract
      rw [build_get (show 18 + (15 * i.val + j.val) < (243 : UInt64).toNat from lt),
        ite_eq_right h1, ite_eq_right h2]
      simp only [h3, h4]
      split
      · have hji : P j i = P i j := congrArg (fun A => A i j) hs
        exact hji ▸ hp j i
      · exact hp i j
  next h => simp [h, withhold] at ok

theorem finish_status {v : Array Float} {e : Elim} {g : Float}
    (ok : (finish v e g).status = 0) : e.status = 0 := by
  by_contra h
  simp [finish, h, withhold] at ok

theorem finish_failed {v : Array Float} {e : Elim} {g : Float}
    (fail : (finish v e g).status ≠ 0) :
    (finish v e g).verdict = 0 ∧ (finish v e g).empty := by
  unfold finish at fail ⊢
  simp only at fail ⊢
  split_ifs at fail ⊢ with h1 h2 h3 h4
  · unfold release at fail ⊢
    simp only at fail ⊢
    split
    next h => simp [h] at fail
    next => exact ⟨rfl, withhold_empty ..⟩
  · exact absurd rfl fail
  · exact absurd rfl fail
  · exact ⟨rfl, withhold_empty ..⟩
  · exact ⟨rfl, withhold_empty ..⟩

theorem finish_sound {v : Array Float} {e : Elim} {g : Float} {q : ℝ}
    {d : ErrorVector} {P : Covariance}
    (fg : Finite g.toBits) (hq : Encloses e.acc q) (hn : 0 ≤ q)
    (hd : ∀ i : Fin 15, Encloses e.r[i.val + 3]! (d i))
    (hp : ∀ i j : Fin 15, Encloses e.a[(i.val + 3) * 18 + (j.val + 3)]! (P i j))
    (hs : Pᵀ = P) (ok : (finish v e g).status = 0) :
    (finish v e g).checked (realOf g) q (vec v) d P := by
  have se := finish_status ok
  let a := clamp e.acc 0.0 e.acc.hi
  have sa : a.status = 0 := by
    by_contra h
    simp [finish, se, ← show a = clamp e.acc 0.0 e.acc.hi from rfl, h, withhold] at ok
  obtain ⟨hc, contained⟩ := clamp_sound sa
  have ha := contained q (hq hc) (zero_lit_value.2.trans_le hn) (hq hc).2.2.2.2
  have up := le_iff_value ha.2.2.1 fg
  have down := lt_iff_value fg ha.2.1
  simp only [finish, se, ← show a = clamp e.acc 0.0 e.acc.hi from rfl, sa,
    beq_self_eq_true, ite_true] at ok ⊢
  split
  next h =>
    rw [ite_eq_left h] at ok
    obtain ⟨verdict, lo, hi, estimates⟩ := release_sound v hd hp hs _ _ ok
    refine ⟨?_, Or.inl ⟨verdict, ?_, ha.2.2.2.2.trans (up.mp h), estimates⟩⟩
    · rw [lo, hi]
      exact ⟨rfl, ha.2⟩
    · rw [hi]; exact up.mp h
  next h =>
    split
    next hl =>
      exact ⟨⟨rfl, ha.2⟩, Or.inr (Or.inl ⟨rfl, down.mp hl,
        lt_of_lt_of_le (down.mp hl) ha.2.2.2.1, withhold_empty ..⟩)⟩
    next hl =>
      exact ⟨⟨rfl, ha.2⟩, Or.inr (Or.inr ⟨rfl, le_of_not_gt (down.not.mp hl),
        lt_of_not_ge (up.not.mp h), withhold_empty ..⟩)⟩

end Imu
