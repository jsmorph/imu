module

public import Imu.FusionMaster
public import Imu.Host

@[expose] public section
namespace Imu.Fusion
open Wasm LeanExe.Pipeline LeanExe.Runtime Verified Imu.Host
open Verified.Examples.HostArrays (selectExports_runtime selectExports_alloc_export memoryCap_congr)

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2500000

def arguments (ps : List UInt64) (ts : List Float) :=
  ps.map Value.i64 ++ ts.map fun t => Value.f64 t.toBits

def Execution {β : Type} [Represent β] (name : String) (as : List (Array Float))
    (ts : List Float) (result : β → Prop) : Prop :=
  ∀ env : HostEnv Unit,
    let heap := initialHeap compiled.tables
    let store := (compiled.module.initialStore : Store Unit)
    let placed := placeAll heap store as
    compiled.module.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    AllocCalls compiled.module env heap store as ∧
    ∃ k, compiled.module.exports.find? (·.name == name) = some {name := name, funcIdx := k} ∧
      Runs false env compiled.module k placed.2.1 (arguments placed.2.2 ts).reverse
        fun final values => ∃ y heap', result y ∧ Represent.owned heap' final values.reverse y ∧
          Ready compiled.module compiled.tables heap' final ∧ heap'.top.toNat ≤ 2 * 65536

theorem start_cap :
    (compiled.module.initialStore : Store Unit).memoryCap compiled.module 0 = 65535 := by
  rw [compiled.module_eq_stated]
  decide +kernel

theorem start_top : (initialHeap compiled.tables).top.toNat = 4096 := by decide +kernel

theorem find_export : ∀ e ∈ compiled.module.exports,
    compiled.module.exports.find? (·.name == e.name) = some e := by
  decide +kernel

theorem execute {α β : Type} [Represent α] [Represent β] {name : String}
    {B : α → Nat} {D : α → Prop} {R : α → β → Prop}
    (master : Master compiled.module compiled.tables name B D R)
    (a : α) (as : List (Array Float)) (ts : List Float) (valid : D a)
    (fits : 4096 + blockBytes as + B a ≤ 2 * 65536)
    (borrow : ∀ (heap : Heap) (store : Store Unit) ps,
      List.Forall₂ (fun p x => heap.Owned store p (x.map Float.toBits)) ps as →
      Represent.borrowed heap store (arguments ps ts) a)
    (moves : ∀ s ps, Represent.moves s ps a = []) :
    Execution name as ts (R a) := by
  intro env heap store placed
  have room : heap.Within store compiled.module (blockBytes as + B a) := by
    unfold Heap.Within
    dsimp only [heap, store]
    rw [start_cap, start_top]
    omega
  have space := room.mono (Nat.le_add_right _ _)
  have runtime : Verified.Runtime compiled.module :=
    selectExports_runtime compiled.program compiled.tables compiled.wrappers
      compiled.literalPool 2 ["ready", "propagate", "observe"]
  obtain ⟨k, hexp, f, call⟩ := master
  refine ⟨(selectExports_alloc_export compiled.program compiled.tables compiled.wrappers
    compiled.literalPool 2 ["ready", "propagate", "observe"]).1,
    allocCalls_of runtime env as fusion_ready.1 fusion_ready.2.1 space, k,
    find_export _ hexp, ?_⟩
  obtain ⟨ready, h⟩ := placeAll_ready fusion_ready as space
  have enough : placed.1.Within placed.2.1 compiled.module (B a) :=
    room.after h.top (memoryCap_congr h.caps _ 0)
  refine (call env _ _ _ a ready (borrow _ _ _ h.arrays)
    (by rw [moves]; exact Separate.nil) (fun i _ => by rw [moves]; exact Apart.nil)
    valid enough).mono ?_
  rintro final values ⟨heap', hr, ho, hv, ht, _⟩
  refine ⟨f a, heap', hr, ho, hv, ?_⟩
  exact ht.trans ((Nat.add_le_add_right h.top (B a)).trans (by rw [start_top]; exact fits))

theorem ready_execution (x p : Array Float) (h : Sized x p) :
    Execution "ready" [x,p] [] (fun ok : Bool =>
      ok = ready x p ∧ (ok = true → Motion.stateOK x = true ∧ (Observation.mat 15 15 p).PosDef)) := by
  refine execute ready_master (x,p) _ _ h ?_ ?_ (fun _ _ => rfl)
  · obtain ⟨hx,hp⟩ := h
    simp only [blockBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  intro heap store ps h
  obtain ⟨p1, _, h1, t1, rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain ⟨p2, _, h2, t2, rfl⟩ := List.forall₂_cons_right_iff.mp t1
  obtain rfl := List.forall₂_nil_right_iff.mp t2
  exact ⟨[.i64 p1], _, rfl, ⟨p1, rfl, h1.borrowed⟩,
    ⟨p2, rfl, h2.borrowed⟩⟩

theorem propagate_execution (x p a b : Array Float) (t l : Float)
    (h : Sized x p) (ha : a.size ≤ 6) (hb : b.size ≤ 6) :
    Execution "propagate" [x,p,a,b] [t,l] (PropagationSpec (x,p,a,b,t,l)) := by
  refine execute propagate_master (x,p,a,b,t,l) _ _ h ?_ ?_ (fun _ _ => rfl)
  · have cost := propagate_cost (x,p,a,b,t,l) h
    obtain ⟨hx,hp⟩ := h
    simp only [blockBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  intro heap store ps h
  obtain ⟨p1, _, h1, t1, rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain ⟨p2, _, h2, t2, rfl⟩ := List.forall₂_cons_right_iff.mp t1
  obtain ⟨p3, _, h3, t3, rfl⟩ := List.forall₂_cons_right_iff.mp t2
  obtain ⟨p4, _, h4, t4, rfl⟩ := List.forall₂_cons_right_iff.mp t3
  obtain rfl := List.forall₂_nil_right_iff.mp t4
  exact ⟨[.i64 p1], _, rfl, ⟨p1, rfl, h1.borrowed⟩,
    ⟨[.i64 p2], _, rfl, ⟨p2, rfl, h2.borrowed⟩,
    ⟨[.i64 p3], _, rfl, ⟨p3, rfl, h3.borrowed⟩,
    ⟨[.i64 p4], _, rfl, ⟨p4, rfl, h4.borrowed⟩,
    rfl⟩⟩⟩⟩

theorem observe_execution (x p g r z n : Array Float) (t l : Float)
    (h : ObservationDomain (x,p,g,r,z,n,t,l)) :
    Execution "observe" [x,p,g,r,z,n] [t,l] (ObservationSpec (x,p,g,r,z,n,t,l)) := by
  refine execute observe_master (x,p,g,r,z,n,t,l) _ _ h ?_ ?_ (fun _ _ => rfl)
  · have cost := observe_cost (x,p,g,r,z,n,t,l) h.1
    dsimp only [ObservationDomain, Sized] at h
    simp only [blockBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  intro heap store ps h
  obtain ⟨p1, _, h1, t1, rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain ⟨p2, _, h2, t2, rfl⟩ := List.forall₂_cons_right_iff.mp t1
  obtain ⟨p3, _, h3, t3, rfl⟩ := List.forall₂_cons_right_iff.mp t2
  obtain ⟨p4, _, h4, t4, rfl⟩ := List.forall₂_cons_right_iff.mp t3
  obtain ⟨p5, _, h5, t5, rfl⟩ := List.forall₂_cons_right_iff.mp t4
  obtain ⟨p6, _, h6, t6, rfl⟩ := List.forall₂_cons_right_iff.mp t5
  obtain rfl := List.forall₂_nil_right_iff.mp t6
  exact ⟨[.i64 p1], _, rfl, ⟨p1, rfl, h1.borrowed⟩,
    ⟨[.i64 p2], _, rfl, ⟨p2, rfl, h2.borrowed⟩,
    ⟨[.i64 p3], _, rfl, ⟨p3, rfl, h3.borrowed⟩,
    ⟨[.i64 p4], _, rfl, ⟨p4, rfl, h4.borrowed⟩,
    ⟨[.i64 p5], _, rfl, ⟨p5, rfl, h5.borrowed⟩,
    ⟨[.i64 p6], _, rfl, ⟨p6, rfl, h6.borrowed⟩,
    rfl⟩⟩⟩⟩⟩⟩

#print axioms ready_execution
#print axioms propagate_execution
#print axioms observe_execution
end Imu.Fusion
