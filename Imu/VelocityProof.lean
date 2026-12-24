module

public import Imu.Velocity
public import Imu.CorrectionProof
public import Imu.InputProof
public import Imu.PositiveProof

@[expose] public section

namespace Imu
open Observation

/-- The two covariance checks apply even when the distance excludes the observation. -/
def Result.spec (out : Result) (v R g b r z prior noise : Array Float) (threshold : Float) :=
  if out.status = 0 then
    ValidObservation v R g b r z threshold ∧ Values prior 225 ∧ Values noise 9 ∧
    (mat 15 15 prior).PosDef ∧ (mat 3 3 noise).PosDef ∧
    out.update v R g b r z prior noise threshold
  else out.verdict = 0 ∧ out.empty

theorem velocity_sound {v R g b r z prior noise : Array Float} (threshold : Float)
    (fits : Fits v R g b r z prior noise) :
    (velocity v R g b r z prior noise threshold).spec v R g b r z prior noise threshold := by
  unfold velocity
  split
  next obs =>
    have valid := validObservation_sound fits obs
    obtain ⟨_, _, _, _, _, _, lp, ln⟩ := fits
    split
    next pp =>
      split
      next pn =>
        unfold Result.spec
        split
        next ok =>
          obtain ⟨_, _, sp, fp, hp, pdp⟩ := positive_sound lp pp
          obtain ⟨_, _, sn, fn, hn, pdn⟩ := positive_sound ln pn
          rw [sp] at fp
          rw [sn] at fn
          exact ⟨valid, ⟨sp, fp⟩, ⟨sn, fn⟩, pdp, pdn, correct_sound valid.1 hp hn ok⟩
        next fail =>
          unfold correct at fail ⊢
          exact finish_failed fail
      next => simp [Result.spec, withhold, Result.empty, LeanExe.Dialect.build_size]
    next => simp [Result.spec, withhold, Result.empty, LeanExe.Dialect.build_size]
  next => simp [Result.spec, withhold, Result.empty, LeanExe.Dialect.build_size]

theorem velocity_withheld {v R g b r z prior noise : Array Float} {threshold : Float}
    (fits : Fits v R g b r z prior noise)
    (hold : (velocity v R g b r z prior noise threshold).verdict ≠ 1) :
    (velocity v R g b r z prior noise threshold).empty := by
  have h := velocity_sound threshold fits
  unfold Result.spec at h
  split at h
  next =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha | hr | hu⟩ := h
    · exact absurd ha.1 hold
    · exact hr.2.2.2
    · exact hu.2.2.2
  next => exact h.2

end Imu
