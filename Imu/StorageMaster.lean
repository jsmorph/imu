module

public import Imu.StorageCompiled
public import Imu.StorageProof
public import Verified.BoundFacts
public import Verified.Master

@[expose] public section
namespace Imu.Storage
open Library.Numerics.Interval Observation Matrix

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000

abbrev Args := Array Float × Array Float × Array Float × Float

theorem positive_bound (a : Array Float) : compiled.positive.bound (a, 15) ≤ 5456 := by
  rw [compiled.positive.bound_eq, compiled.points.bound_eq]
  split_ifs <;> decide +kernel

theorem retain_bound (a : Array Interval) (s : Array Float) (l : Float) :
    compiled.retain.bound (a, s, l) ≤ 9216 := by
  have h := positive_bound (stored a (diagonal a s))
  rw [compiled.retain.bound_eq]
  simp only [compiled.diagonal.bound_eq, compiled.relative.bound_eq, compiled.stored.bound_eq,
    compiled.fail.bound_eq, Verified.blockCost_eq, UInt64.reduceToNat]
  split_ifs <;> omega

theorem correction_bound (x : Args) : compiled.correction.bound x ≤ 1536 := by
  obtain ⟨lo, hi, s, l⟩ := x
  rw [compiled.correction.bound_eq]
  simp only [compiled.endpoints.bound_eq, compiled.spread.bound_eq, compiled.fail.bound_eq]
  split_ifs <;> decide +kernel

theorem covariance_bound (x : Args) : compiled.covariance.bound x ≤ 16384 := by
  obtain ⟨lo, hi, s, l⟩ := x
  have h := retain_bound (endpoints lo hi 225) s l
  rw [compiled.covariance.bound_eq]
  simp only [compiled.endpoints.bound_eq, compiled.fail.bound_eq, Verified.blockCost_eq,
    UInt64.reduceToNat]
  split_ifs <;> omega

theorem transport_bound (x : Args) : compiled.transport.bound x ≤ 36864 := by
  obtain ⟨t, p, s, l⟩ := x
  have hp := positive_bound p
  have h := retain_bound (transform t p) s l
  rw [compiled.transport.bound_eq]
  simp only [compiled.transform.bound_eq, compiled.dotRows.bound_eq, compiled.points.bound_eq,
    compiled.fail.bound_eq, Verified.blockCost_eq, UInt64.reduceToNat]
  split_ifs <;> omega

theorem storage_ready : Verified.Ready compiled.module compiled.tables
    (Verified.initialHeap compiled.tables) compiled.module.initialStore :=
  Verified.Ready.initial rfl compiled.initial

theorem correction_master :
    Verified.Master compiled.module compiled.tables "correction" (fun _ : Args => 1536)
      (fun ⟨_,_,s,_⟩ => s.size < 2^64)
      (fun ⟨a,b,s,l⟩ (out : Output) =>
        out = correction a b s l ∧ (out.1 = 0 → Accurate out.2 a b s l)) :=
  .of_trapFree (.ofA compiled.correction.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (correction_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (correction_bound x) _))
    fun _ _ _ ⟨_,_,_,_⟩ _ fit => ⟨rfl, correction_sound fit⟩

theorem covariance_master :
    Verified.Master compiled.module compiled.tables "covariance" (fun _ : Args => 16384)
      (fun ⟨_,_,s,_⟩ => s.size < 2^64)
      (fun ⟨lo,hi,s,l⟩ (out : Output) =>
        out = covariance lo hi s l ∧ (out.1 = 0 → ∀ P : Covariance, Pᵀ = P →
          (∀ i j, mat 15 15 lo i j ≤ P i j) → (∀ i j, P i j ≤ mat 15 15 hi i j) →
          Bounded out.2 P l)) :=
  .of_trapFree (.ofA compiled.covariance.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (covariance_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (covariance_bound x) _))
    fun _ _ _ ⟨_,_,_,_⟩ _ fit => ⟨rfl, fun ok _ => covariance_sound fit ok⟩

theorem transport_master :
    Verified.Master compiled.module compiled.tables "transport" (fun _ : Args => 36864)
      (fun ⟨_,p,s,_⟩ => p.size < 2^64 ∧ s.size < 2^64)
      (fun ⟨t,p,s,l⟩ (out : Output) =>
        out = transport t p s l ∧ (out.1 = 0 →
          (mat 15 15 p).PosDef ∧
            Bounded out.2 (mat 15 15 t * mat 15 15 p * (mat 15 15 t)ᵀ) l)) :=
  .of_trapFree (.ofA compiled.transport.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (transport_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (transport_bound x) _))
    fun _ _ _ ⟨_,_,_,_⟩ _ ⟨fp,fs⟩ => ⟨rfl, transport_sound fp fs⟩

#print axioms correction_master
#print axioms covariance_master
#print axioms transport_master
end Imu.Storage
