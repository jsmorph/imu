module

public import LeanExe.Native.Proof.MemOps
public import Verified.Examples.HostArrays

@[expose] public section

namespace Imu.Native
open Wasm LClight LeanExe.Native LeanExe.ProofKit
open Verified.Examples.HostArrays (writeArray)

variable {A : Archi} {E : Env} {s : Store Unit} {m : mem}

/-- A checked store of one word of the translated memory. -/
def put (A : Archi) (E : Env) (m : mem) (a : UInt32) (x : UInt64) : Option mem :=
  Mem.store A .Mint64 m E.mem a.toNat (.Vlong x)

theorem put_rel (hE : EnvOk E) (hs : StoreRel A E s m) (hz : StatusRel A E m 0)
    (a : UInt32) (x : UInt64) (hroom : a.toNat + 8 ≤ 65536 * E.cap) (hal : a.toNat % 8 = 0) :
    ∃ m', put A E m a x = some m' ∧
      StoreRel A E { s with mem := s.mem.write64 a x } m' ∧ StatusRel A E m' 0 := by
  have h := hs.2.valid_word hroom hal
  have hw : Mem.SameExcept E.mem m (Mem.stored A .Mint64 m E.mem a.toNat (.Vlong x)) :=
    Mem.SameExcept.of_stored _ _ _ _ _
  refine ⟨_, ?_, ⟨hs.1.sameExcept hw hE.mem_not, hs.2.store_word hE a x⟩,
    hz.sameExcept hw (Ne.symm hE.mem_status)⟩
  unfold put Mem.store
  rw [ite_eq_left h]
  rfl

def elements (A : Archi) (E : Env) (m : mem) (p : UInt64) (ws : Array UInt64)
    (n : Nat) : Option mem :=
  (List.range n).foldlM (fun acc i => put A E acc (UInt64Array.wordAddress p (i + 1)) ws[i]!) m

theorem elements_rel (hE : EnvOk E) (hs : StoreRel A E s m) (hz : StatusRel A E m 0)
    {p : UInt64} {ws : Array UInt64}
    (hroom : p.toNat + 8 * (ws.size + 1) ≤ 65536 * E.cap)
    (hfit : p.toNat + 8 * (ws.size + 1) ≤ 4294967296) (hal : p.toNat % 8 = 0) :
    ∀ n, n ≤ ws.size → ∃ m', elements A E m p ws n = some m' ∧
      StoreRel A E ((List.range n).foldl (fun acc i => UInt64Array.writeElement acc p i ws[i]!) s)
        m' ∧ StatusRel A E m' 0
  | 0, _ => ⟨m, rfl, hs, hz⟩
  | n + 1, hn => by
    obtain ⟨m₁, h₁, hr, hz₁⟩ := elements_rel hE hs hz hroom hfit hal n (by omega)
    have ha := UInt64Array.wordAddress_toNat (word := n + 1) hfit (by omega)
    obtain ⟨m₂, h₂, hr₂, hz₂⟩ :=
      put_rel hE hr hz₁ (UInt64Array.wordAddress p (n + 1)) ws[n]! (by omega) (by omega)
    refine ⟨m₂, ?_, ?_, hz₂⟩
    · unfold elements at h₁ ⊢
      rw [List.range_succ, List.foldlM_append, h₁]
      simp [h₂]
    · rw [List.range_succ, List.foldl_append]
      exact hr₂

/-- The length and elements in the order used by the host.  A failed memory access gives
`none`. -/
def write (A : Archi) (E : Env) (m : mem) (p : UInt64) (ws : Array UInt64) : Option mem := do
  let next ← put A E m p.toUInt32 (UInt64.ofNat ws.size)
  elements A E next p ws ws.size

theorem write_rel (hE : EnvOk E) (hs : StoreRel A E s m) (hz : StatusRel A E m 0)
    (p : UInt64) (ws : Array UInt64)
    (room : p.toNat + 8 * (ws.size + 1) ≤ 65536 * E.cap)
    (fit : p.toNat + 8 * (ws.size + 1) ≤ 4294967296) (hal : p.toNat % 8 = 0) :
    ∃ m', write A E m p ws = some m' ∧ StoreRel A E (writeArray s p ws) m' ∧
      StatusRel A E m' 0 := by
  have hp : p.toUInt32.toNat = p.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨m₁, h₁, hr, hz₁⟩ := put_rel hE hs hz p.toUInt32 (UInt64.ofNat ws.size)
    (by omega) (by omega)
  obtain ⟨m₂, h₂, hr₂, hz₂⟩ := elements_rel hE hr hz₁ room fit hal ws.size (le_refl _)
  exact ⟨m₂, by unfold write; rw [h₁]; exact h₂, hr₂, hz₂⟩

end Imu.Native
