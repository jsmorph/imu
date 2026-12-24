module

public import Imu.StorageProof

@[expose] public section
namespace Imu.Storage
open Observation Matrix
open Library.Numerics.Filters.Kalman (realOf)

theorem block_get (a : Array Float) (sz : a.size = 243) (i j : Fin 15) :
    mat 15 15 (a.extract 18 243) i j = realOf a[18 + (15 * i.val + j.val)]! := by
  have h : 15 * i.val + j.val < 225 := by omega
  have len : (a.extract 18 243).size = 225 := by simp [sz]
  unfold mat
  rw [getElem!_pos _ _ (by omega), Array.getElem_extract, getElem!_pos _ _ (by omega)]

def posteriorWords (out : Result) (scales : Array Float) (limit : Float) : Output :=
  covariance (out.lower.extract 18 243) (out.upper.extract 18 243) scales limit

/-- The stored block of an accepted observation dominates the exact linear posterior. -/
theorem posterior_words {out : Result} {v R g b r z prior noise scales : Array Float}
    {threshold limit : Float} (h : out.spec v R g b r z prior noise threshold)
    (acc : out.verdict = 1) (fit : scales.size < 2^64)
    (ok : (posteriorWords out scales limit).1 = 0) :
    Bounded (posteriorWords out scales limit).2 (posterior R g b r prior noise) limit := by
  obtain ⟨hs, pd, cov, _⟩ := spec_accepted_posterior h acc
  have sym : (posterior R g b r prior noise)ᵀ = posterior R g b r prior noise := by
    simpa [conjTranspose_eq_transpose_of_trivial] using pd.isHermitian.eq
  unfold Result.spec at h
  rw [ite_eq_left hs] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, checks⟩ := h
  rcases checks with ⟨_, _, _, e⟩ | ⟨v2, _⟩ | ⟨v0, _⟩
  · apply covariance_sound fit ok sym
    · intro i j
      rw [block_get _ e.1 i j]
      exact (cov i j).2.2.2.1
    · intro i j
      rw [block_get _ e.2.1 i j]
      exact (cov i j).2.2.2.2
  · rw [v2] at acc; exact absurd acc (by decide)
  · rw [v0] at acc; exact absurd acc (by decide)

/-- A successful reset keeps the bound on the entire posterior for the supplied transform.
The width limit at this step compares with the transform of the previously stored matrix. -/
theorem reuse {b t s : Array Float} {P : Covariance} {previous limit : Float}
    (h : Bounded b P previous) (fit : s.size < 2^64)
    (ok : (transport t b s limit).1 = 0) :
    let B := mat 15 15 (transport t b s limit).2
    let T := mat 15 15 t
    B.PosDef ∧ (B - T * P * Tᵀ).PosSemidef := by
  have sz : b.size = 225 := h.1.1
  obtain ⟨_, result⟩ := transport_sound (by rw [sz]; decide) fit ok
  exact ⟨result.2.1, propagated_bound result.2.2.1 h.2.2.1⟩

end Imu.Storage
