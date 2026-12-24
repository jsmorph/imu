module

public import Imu.Input
public import Demos.Gate.Checks
public import Library.Numerics.Filters.Kalman.Soundness

@[expose] public section

namespace Imu
open Library.Numerics.Interval LeanExe.ProofKit
open Library.Numerics.Filters.Kalman (realOf)
open CodeLib.IEEE64 (Finite)

set_option exponentiation.threshold 4096

def Fits (v R g b r z prior noise : Array Float) : Prop :=
  v.size < 2^64 ∧ R.size < 2^64 ∧ g.size < 2^64 ∧ b.size < 2^64 ∧ r.size < 2^64 ∧
  z.size < 2^64 ∧ prior.size < 2^64 ∧ noise.size < 2^64

def Values (a : Array Float) (n : ℕ) : Prop :=
  a.size = n ∧ ∀ k < n, Finite a[k]!.toBits

def ValidObservation (v R g b r z : Array Float) (threshold : Float) : Prop :=
  Finite threshold.toBits ∧ 0 ≤ realOf threshold ∧ Values v 3 ∧ Values R 9 ∧
  Values g 3 ∧ Values b 3 ∧ Values r 3 ∧ Values z 3

theorem sizedFinite_sound {a : Array Float} {n : UInt64} (fit : a.size < 2^64)
    (ok : sizedFinite a n = true) : Values a n.toNat := by
  unfold sizedFinite at ok
  split at ok
  next size =>
    have eq := congrArg UInt64.toNat (beq_iff_eq.mp size)
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fit] at eq
    exact ⟨eq, Demos.Gate.allFinite_sound ok⟩
  next => contradiction

theorem validObservation_sound {v R g b r z prior noise : Array Float} {threshold : Float}
    (fits : Fits v R g b r z prior noise)
    (ok : validObservation v R g b r z threshold = true) :
    ValidObservation v R g b r z threshold := by
  obtain ⟨lv, lR, lg, lb, lr, lz, _, _⟩ := fits
  simp only [validObservation, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ft, hn⟩, fv⟩, fR⟩, fg⟩, fb⟩, fr⟩, fz⟩ := ok
  have ht := (finite_iff _).mp ft
  have nonneg := (le_iff_value zero_lit_value.1 ht).mp (of_decide_eq_true hn)
  rw [zero_lit_value.2] at nonneg
  exact ⟨ht, nonneg, sizedFinite_sound lv fv, sizedFinite_sound lR fR, sizedFinite_sound lg fg,
    sizedFinite_sound lb fb, sizedFinite_sound lr fr, sizedFinite_sound lz fz⟩

end Imu
