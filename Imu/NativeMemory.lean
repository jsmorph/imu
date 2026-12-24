module

public import LeanExe.Native.Proof.MemOps
public import Verified.Examples.HostArrays

@[expose] public section

namespace Imu.Native
open Wasm LClight LeanExe.Native LeanExe.ProofKit
open Verified.Examples.HostArrays (writeArray)

variable {A : Archi} {E : Env} {s : Store Unit} {m : mem}

inductive StoreWidth where
  | word
  | byte

/-- Little-endian stores in the order of the native host's `write_u64_at`. -/
def putBytes (A : Archi) (E : Env) (m : mem) (a : UInt32) (x : UInt64) (n : Nat) : Option mem :=
  (List.range n).foldlM (fun acc i =>
    Mem.store A .Mint8unsigned acc E.mem (a.toNat + i : Nat)
      (.Vint (UInt32.ofNat ((x >>> UInt64.ofNat (8 * i)).toNat % 256)))) m

private theorem bytePrefix (hs : StoreRel A E s m) (a : UInt32) (x : UInt64)
    (hroom : a.toNat + 8 ≤ 65536 * E.cap) :
    ∀ n, n ≤ 8 → ∃ m', putBytes A E m a x n = some m' ∧ Mem.SameExcept E.mem m m' ∧
      ∀ i : Nat, ZMap.get (i : _root_.Int) (Mem.contents_of m' E.mem) =
        if a.toNat ≤ i ∧ i < a.toNat + n then .Byte (nbyte x.toNat (i - a.toNat))
        else ZMap.get (i : _root_.Int) (Mem.contents_of m E.mem)
  | 0, _ => ⟨m, rfl, .refl _ _, fun i => by rw [ite_eq_right (by omega)]⟩
  | n + 1, hn => by
    obtain ⟨m₁, h₁, same, bytes⟩ := bytePrefix hs a x hroom n (by omega)
    have valid : Mem.valid_access m₁ .Mint8unsigned E.mem (a.toNat + n : Nat) .Writable := by
      rw [same.valid_access_eq]
      exact hs.2.valid_byte (by omega)
    let y := val.Vint (UInt32.ofNat ((x >>> UInt64.ofNat (8 * n)).toNat % 256))
    refine ⟨Mem.stored A .Mint8unsigned m₁ E.mem (a.toNat + n : Nat) y, ?_,
      same.trans (Mem.SameExcept.of_stored _ _ _ _ _), fun i => ?_⟩
    · unfold putBytes at h₁ ⊢
      rw [List.range_succ, List.foldlM_append, h₁]
      simpa [y] using Mem.store_ok (A := A) y valid
    · unfold y
      rw [Mem.contents_stored_same, encode_cbyte, shift_byte x n (by omega)]
      rcases Nat.lt_trichotomy i (a.toNat + n) with lt | rfl | gt
      · rw [Mem.setN_outside _ _ _ _ (by omega), bytes i]
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
        simpa using Mem.setN_at [.Byte (nbyte x.toNat n)] ((a.toNat + n : Nat) : _root_.Int)
          (Mem.contents_of m₁ E.mem) 0 (by simp)
      · rw [Mem.setN_above _ _ _ _ (by simp; omega), bytes i, ite_eq_right (by omega), ite_eq_right (by omega)]

def put (width : StoreWidth) (A : Archi) (E : Env) (m : mem) (a : UInt32) (x : UInt64) :
    Option mem :=
  match width with
  | .word => Mem.store A .Mint64 m E.mem a.toNat (.Vlong x)
  | .byte => putBytes A E m a x 8

variable (width : StoreWidth)

theorem put_rel (hE : EnvOk E) (hs : StoreRel A E s m) (hz : StatusRel A E m 0)
    (a : UInt32) (x : UInt64) (hroom : a.toNat + 8 ≤ 65536 * E.cap) (hal : a.toNat % 8 = 0) :
    ∃ m', put width A E m a x = some m' ∧
      StoreRel A E { s with mem := s.mem.write64 a x } m' ∧ StatusRel A E m' 0 := by
  cases width with
  | word =>
    have hw : Mem.SameExcept E.mem m (Mem.stored A .Mint64 m E.mem a.toNat (.Vlong x)) :=
      Mem.SameExcept.of_stored _ _ _ _ _
    exact ⟨_, Mem.store_ok _ (hs.2.valid_word hroom hal),
      ⟨hs.1.sameExcept hw hE.mem_not, hs.2.store_word hE a x⟩,
      hz.sameExcept hw (Ne.symm hE.mem_status)⟩
  | byte =>
    obtain ⟨m', written, hw, bytes⟩ := bytePrefix hs a x hroom 8 (by decide)
    refine ⟨m', written, ⟨hs.1.sameExcept hw hE.mem_not, ?_⟩,
      hz.sameExcept hw (Ne.symm hE.mem_status)⟩
    refine hs.2.store_bytes (q := a.toUInt64) (x := x) hE hw ?_ a (by simp)
    intro i
    rw [bytes i, UInt32.toNat_toUInt64]
    split_ifs <;> first | rfl | omega

def elements (A : Archi) (E : Env) (m : mem) (p : UInt64) (ws : Array UInt64)
    (n : Nat) : Option mem :=
  (List.range n).foldlM (fun acc i => put width A E acc (UInt64Array.wordAddress p (i + 1)) ws[i]!) m

theorem elements_rel (hE : EnvOk E) (hs : StoreRel A E s m) (hz : StatusRel A E m 0)
    {p : UInt64} {ws : Array UInt64}
    (hroom : p.toNat + 8 * (ws.size + 1) ≤ 65536 * E.cap)
    (hfit : p.toNat + 8 * (ws.size + 1) ≤ 4294967296) (hal : p.toNat % 8 = 0) :
    ∀ n, n ≤ ws.size → ∃ m', elements width A E m p ws n = some m' ∧
      StoreRel A E ((List.range n).foldl (fun acc i => UInt64Array.writeElement acc p i ws[i]!) s)
        m' ∧ StatusRel A E m' 0
  | 0, _ => ⟨m, rfl, hs, hz⟩
  | n + 1, hn => by
    obtain ⟨m₁, h₁, hr, hz₁⟩ := elements_rel hE hs hz hroom hfit hal n (by omega)
    have ha := UInt64Array.wordAddress_toNat (word := n + 1) hfit (by omega)
    obtain ⟨m₂, h₂, hr₂, hz₂⟩ :=
      put_rel width hE hr hz₁ (UInt64Array.wordAddress p (n + 1)) ws[n]! (by omega) (by omega)
    refine ⟨m₂, ?_, ?_, hz₂⟩
    · unfold elements at h₁ ⊢
      rw [List.range_succ, List.foldlM_append, h₁]
      simp [h₂]
    · rw [List.range_succ, List.foldl_append]
      exact hr₂

/-- The length and elements in the order used by the host.  A failed memory access gives
`none`. -/
def write (A : Archi) (E : Env) (m : mem) (p : UInt64) (ws : Array UInt64) : Option mem := do
  let next ← put width A E m p.toUInt32 (UInt64.ofNat ws.size)
  elements width A E next p ws ws.size

theorem write_rel (hE : EnvOk E) (hs : StoreRel A E s m) (hz : StatusRel A E m 0)
    (p : UInt64) (ws : Array UInt64)
    (room : p.toNat + 8 * (ws.size + 1) ≤ 65536 * E.cap)
    (fit : p.toNat + 8 * (ws.size + 1) ≤ 4294967296) (hal : p.toNat % 8 = 0) :
    ∃ m', write width A E m p ws = some m' ∧ StoreRel A E (writeArray s p ws) m' ∧
      StatusRel A E m' 0 := by
  have hp : p.toUInt32.toNat = p.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨m₁, h₁, hr, hz₁⟩ := put_rel width hE hs hz p.toUInt32 (UInt64.ofNat ws.size)
    (by omega) (by omega)
  obtain ⟨m₂, h₂, hr₂, hz₂⟩ := elements_rel width hE hr hz₁ room fit hal ws.size (le_refl _)
  exact ⟨m₂, by unfold write; rw [h₁]; exact h₂, hr₂, hz₂⟩

end Imu.Native
