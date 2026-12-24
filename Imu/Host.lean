module

public import Imu.Master
public import Verified.Examples.HostArrays

@[expose] public section

/-! The host's placement of the arguments of `velocity`.

A host places an array of `n` floats by calling the export `alloc` on `8 * (n + 1)` bytes and
writing, little-endian, the length and the bit patterns of the floats at the returned address,
before its next call of `alloc`.  `Verified.Examples.HostArrays.place` models one placement as the
final store and result of `alloc` followed by those writes.  `placeAll` applies it to a list of
arrays in order, and `placeAll_spec` and `placeAll_bump` state by induction over the list what the
placements leave.  The placements of `[v, R, g, b, r, z, prior, noise]` follow the order of
`host/velocity.mjs`, and `params` lists their addresses and the threshold's bit pattern as the
parameters of `velocity`.

`hostCall_initial` states, on the store in which `compiled.module` starts, that the placements of
arrays of at most 258 elements in total leave a ready store whose parameters represent the
arguments as borrowed values that move no object, with `top` at most 6,608 and room for the 57,280
bytes of `velocity_master`.  `hostCall_runs` applies `velocity_master` there: the call of
function 50, the export `velocity`, returns the words of `velocity v R g b r z prior noise t`
without a trap and leaves `top` at most 63,888.  `hostCall_ready_runs` states the call from any
ready store with room for the blocks and the 57,280 bytes, such as the store that earlier calls
leave in the same instance.  `allocCalls_initial` states the eight calls of the export `alloc` that
give the placements.

These theorems concern the stores of Talos's model.  The host's writes are those of
`Verified.Examples.HostArrays.writeArray`, and the host must make no other call, write, or memory
growth between its first call of `alloc` and its call of `velocity`, as the documentation of
`Verified.Examples.HostArrays` lists.  The bounds on `top` state nothing about the number of
pages of the memory, which the model grows on demand up to the module's cap of 65,535 pages, and
nothing about the execution of the JavaScript or C code of a host. -/

namespace Imu.Host
open Wasm LeanExe.Pipeline LeanExe.Runtime Verified
open Verified.Examples.HostArrays (place place_newArray place_top place_bump fits_of_room
  arrayBytes arrayBytes_toNat allocSize_arrayBytes writeArray selectExports_runtime
  selectExports_alloc_export)

/-- The bytes of the blocks of the arrays `as`: `8 n + 56` for an array of `n` elements. -/
def blockBytes (as : List (Array Float)) : Nat := (as.map fun a => 8 * a.size + 56).sum

theorem blockBytes_cons (a : Array Float) (as : List (Array Float)) :
    blockBytes (a :: as) = 8 * a.size + 56 + blockBytes as := by
  simp [blockBytes]

/-- The placements of the bit patterns of the arrays `as` in order: the last heap and store and
the addresses of the arrays. -/
def placeAll : Heap → Store Unit → List (Array Float) → Heap × Store Unit × List UInt64
  | heap, store, [] => (heap, store, [])
  | heap, store, a :: as =>
    let p := place heap store (a.map Float.toBits)
    let rest := placeAll p.heap p.store as
    (rest.1, rest.2.1, p.ptr :: rest.2.2)

/-- What the placements of `as` from `heap` and `store` leave in `out`: the allocator invariant,
the memory caps, `top` raised by at most the blocks, every array borrowed or owned before still
borrowed or owned, and each array of `as` owned at its address. -/
structure Placed (heap : Heap) (store : Store Unit) (as : List (Array Float))
    (out : Heap × Store Unit × List UInt64) : Prop where
  at_ : out.1.At out.2.1
  caps : out.2.1.memoryCaps = store.memoryCaps
  top : out.1.top.toNat ≤ heap.top.toNat + blockBytes as
  borrowed : ∀ p ws, heap.Borrowed store p ws → out.1.Borrowed out.2.1 p ws
  owned : ∀ p ws, heap.Owned store p ws → out.1.Owned out.2.1 p ws
  arrays : List.Forall₂ (fun p a => out.1.Owned out.2.1 p (a.map Float.toBits)) out.2.2 as

private theorem need_toNat (a : Array Float) (h : a.size < 536870912) :
    (allocSize (arrayBytes (a.map Float.toBits).size)).toNat = 8 * (a.size + 1) := by
  rw [Array.size_map, allocSize_arrayBytes h, arrayBytes_toNat h]

/-- The placements from a heap with room for their blocks below `4294901760` leave `Placed`. -/
theorem placeAll_spec : ∀ (as : List (Array Float)) {heap : Heap} {store : Store Unit},
    heap.At store → heap.top.toNat + blockBytes as ≤ 4294901760 →
    Placed heap store as (placeAll heap store as)
  | [], heap, store, hAt, _ =>
    ⟨hAt, rfl, by simp [placeAll, blockBytes], fun _ _ h => h, fun _ _ h => h, .nil⟩
  | a :: as, heap, store, hAt, hroom => by
    rw [blockBytes_cons] at hroom
    have hs : (a.map Float.toBits).size = a.size := Array.size_map ..
    have hFits : heap.Fits (allocSize (arrayBytes (a.map Float.toBits).size)) :=
      fits_of_room (by rw [need_toNat a (by omega)]; omega)
    have hA := place_newArray hAt hFits (by rw [hs]; omega)
    have hT := place_top (store := store) hFits (by rw [hs]; omega)
    rw [hs] at hT
    have ih := placeAll_spec as hA.at_ (by omega)
    have e : placeAll heap store (a :: as) =
        ((placeAll (place heap store (a.map Float.toBits)).heap
            (place heap store (a.map Float.toBits)).store as).1,
          (placeAll (place heap store (a.map Float.toBits)).heap
            (place heap store (a.map Float.toBits)).store as).2.1,
          (place heap store (a.map Float.toBits)).ptr ::
            (placeAll (place heap store (a.map Float.toBits)).heap
              (place heap store (a.map Float.toBits)).store as).2.2) := rfl
    rw [e]
    have ht := ih.top
    exact ⟨ih.at_, ih.caps.trans hA.caps, by dsimp only; rw [blockBytes_cons]; omega,
      fun p ws h => ih.borrowed p ws (hA.borrowed p ws h),
      fun p ws h => ih.owned p ws (hA.ownedKeep p ws h).1,
      .cons (ih.owned _ _ hA.owned) ih.arrays⟩

/-- From a heap without free blocks, the placements fill the blocks one after the other, so
`top` rises by exactly the blocks and the free list stays empty. -/
theorem placeAll_bump : ∀ (as : List (Array Float)) {heap : Heap} {store : Store Unit},
    heap.free = [] → heap.top.toNat + blockBytes as ≤ 4294967296 →
    (placeAll heap store as).1.top.toNat = heap.top.toNat + blockBytes as ∧
      (placeAll heap store as).1.free = []
  | [], heap, store, hfree, _ => ⟨by simp [placeAll, blockBytes], hfree⟩
  | a :: as, heap, store, hfree, hroom => by
    rw [blockBytes_cons] at hroom
    have hs : (a.map Float.toBits).size = a.size := Array.size_map ..
    obtain ⟨-, ht, hf⟩ := place_bump (store := store) (ws := a.map Float.toBits) hfree
      (by rw [hs]; omega)
    rw [hs] at ht
    have ih := placeAll_bump as (heap := (place heap store (a.map Float.toBits)).heap)
      (store := (place heap store (a.map Float.toBits)).store) hf (by omega)
    exact ⟨by rw [blockBytes_cons]; have := ih.1; simp only [placeAll]; omega, ih.2⟩

/-- From a ready store with room for the blocks within its cap, the placements leave a ready
store. -/
theorem placeAll_ready {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (as : List (Array Float))
    (hroom : heap.Within store m (blockBytes as)) :
    Ready m tables (placeAll heap store as).1 (placeAll heap store as).2.1 ∧
      Placed heap store as (placeAll heap store as) := by
  obtain ⟨hAt, hCap, hTab⟩ := hR
  unfold Heap.Within at hroom
  have h := placeAll_spec as hAt (by omega)
  exact ⟨⟨h.at_, memoryCap_le_of_caps h.caps hCap, fun i hi => h.borrowed _ _ (hTab i hi)⟩, h⟩

/-- The parameters of the call of `velocity`: the addresses `ps` of the eight arrays and the bit
pattern of the threshold. -/
def params (ps : List UInt64) (t : Float) : List Value := ps.map Value.i64 ++ [.f64 t.toBits]

/-- Eight owned arrays at the addresses `ps` and the threshold's bit pattern represent the
arguments of `velocity` as borrowed values. -/
theorem borrowed_args {heap : Heap} {store : Store Unit} {ps : List UInt64}
    {v R g b r z prior noise : Array Float} (t : Float)
    (h : List.Forall₂ (fun p a => heap.Owned store p (a.map Float.toBits)) ps
      [v, R, g, b, r, z, prior, noise]) :
    Represent.borrowed heap store (params ps t)
      ((v, R, g, b, r, z, prior, noise, t) : Arguments) := by
  obtain ⟨p1, q1, h1, t1, rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain ⟨p2, q2, h2, t2, rfl⟩ := List.forall₂_cons_right_iff.mp t1
  obtain ⟨p3, q3, h3, t3, rfl⟩ := List.forall₂_cons_right_iff.mp t2
  obtain ⟨p4, q4, h4, t4, rfl⟩ := List.forall₂_cons_right_iff.mp t3
  obtain ⟨p5, q5, h5, t5, rfl⟩ := List.forall₂_cons_right_iff.mp t4
  obtain ⟨p6, q6, h6, t6, rfl⟩ := List.forall₂_cons_right_iff.mp t5
  obtain ⟨p7, q7, h7, t7, rfl⟩ := List.forall₂_cons_right_iff.mp t6
  obtain ⟨p8, q8, h8, t8, rfl⟩ := List.forall₂_cons_right_iff.mp t7
  obtain rfl := List.forall₂_nil_right_iff.mp t8
  show Represent.borrowed heap store [.i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6,
    .i64 p7, .i64 p8, .f64 t.toBits] _
  exact ⟨[.i64 p1], _, rfl, ⟨p1, rfl, h1.borrowed⟩, [.i64 p2], _, rfl, ⟨p2, rfl, h2.borrowed⟩,
    [.i64 p3], _, rfl, ⟨p3, rfl, h3.borrowed⟩, [.i64 p4], _, rfl, ⟨p4, rfl, h4.borrowed⟩,
    [.i64 p5], _, rfl, ⟨p5, rfl, h5.borrowed⟩, [.i64 p6], _, rfl, ⟨p6, rfl, h6.borrowed⟩,
    [.i64 p7], _, rfl, ⟨p7, rfl, h7.borrowed⟩, [.i64 p8], _, rfl, ⟨p8, rfl, h8.borrowed⟩, rfl⟩

/-- The arguments of `velocity` move no object, whatever their parameters. -/
theorem moves_args (store : Store Unit) (params : List Value)
    (v R g b r z prior noise : Array Float) (t : Float) :
    Represent.moves store params ((v, R, g, b, r, z, prior, noise, t) : Arguments) = [] := rfl

set_option maxRecDepth 100000 in
/-- The store in which `compiled.module` starts caps the memory at 65,535 pages. -/
theorem initial_cap :
    (compiled.module.initialStore : Store Unit).memoryCap compiled.module 0 = 65535 := by
  rw [compiled.module_eq_stated]
  decide +kernel

theorem initial_top : (initialHeap compiled.tables).top.toNat = 4096 := by decide +kernel

theorem initial_free : (initialHeap compiled.tables).free = [] := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Function 50 is the only export named `velocity`. -/
theorem velocity_index (k : Nat)
    (h : ({ name := "velocity", funcIdx := k } : Wasm.Export) ∈ compiled.module.exports) :
    k = 50 := by
  have key : ∀ e ∈ compiled.module.exports, e.name = "velocity" → e.funcIdx = 50 := by
    decide +kernel
  exact key _ h rfl

/-- The conclusions of `hostCall_initial` for any ready store of `compiled.module` whose heap has
`top` 4096 and no free block and whose cap permits at least one page. -/
theorem hostCall_start {heap : Heap} {store : Store Unit} {cap : ℕ}
    (hR : Ready compiled.module compiled.tables heap store) (htop : heap.top.toNat = 4096)
    (hfree : heap.free = []) (hcap : store.memoryCap compiled.module 0 = cap) (hpos : 0 < cap)
    (v R g b r z prior noise : Array Float) (t : Float)
    (hsize : v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
      noise.size ≤ 258) :
    let out := placeAll heap store [v, R, g, b, r, z, prior, noise]
    Ready compiled.module compiled.tables out.1 out.2.1 ∧
      Represent.borrowed out.1 out.2.1 (params out.2.2 t)
        ((v, R, g, b, r, z, prior, noise, t) : Arguments) ∧
      Represent.moves out.2.1 (params out.2.2 t)
        ((v, R, g, b, r, z, prior, noise, t) : Arguments) = [] ∧
      Fits v R g b r z prior noise ∧
      out.1.top.toNat = 4544 + 8 * (v.size + R.size + g.size + b.size + r.size + z.size +
        prior.size + noise.size) ∧
      out.1.top.toNat ≤ 6608 ∧
      out.2.1.memoryCap compiled.module 0 = cap ∧
      out.1.Within out.2.1 compiled.module 57280 := by
  intro out
  have hb : blockBytes [v, R, g, b, r, z, prior, noise] =
      448 + 8 * (v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
        noise.size) := by
    simp only [blockBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hroom : heap.Within store compiled.module (blockBytes [v, R, g, b, r, z, prior, noise]) := by
    unfold Heap.Within
    rw [hcap, htop, hb]
    omega
  obtain ⟨hReady, hPlaced⟩ := placeAll_ready hR _ hroom
  have hTop := (placeAll_bump [v, R, g, b, r, z, prior, noise] (store := store) hfree
    (by rw [htop, hb]; omega)).1
  rw [htop, hb] at hTop
  have hCap : out.2.1.memoryCap compiled.module 0 = cap :=
    (Verified.Examples.HostArrays.memoryCap_congr hPlaced.caps _ 0).trans hcap
  have hTop' : out.1.top.toNat = 4544 + 8 * (v.size + R.size + g.size + b.size + r.size +
      z.size + prior.size + noise.size) := by
    show (placeAll heap store [v, R, g, b, r, z, prior, noise]).1.top.toNat = _
    omega
  refine ⟨hReady, borrowed_args t hPlaced.arrays, moves_args _ _ _ _ _ _ _ _ _ _ _, ?_,
    hTop', by omega, hCap, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · unfold Heap.Within
    rw [hCap, hTop']
    omega

/-- The placements of the arguments, at most 258 elements in total, in the order of
`host/velocity.mjs`, on the store in which `compiled.module` starts leave a ready store in which the
parameters represent the arguments as borrowed values that move no object.  The arguments meet
`Fits`, `top` is `4544 + 8 · (total elements)`, at most 6,608, and `top` can rise by the 57,280
bytes of `velocity_master` within the cap of 65,535 pages. -/
theorem hostCall_initial (v R g b r z prior noise : Array Float) (t : Float)
    (hsize : v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
      noise.size ≤ 258) :
    let out := placeAll (initialHeap compiled.tables) compiled.module.initialStore
      [v, R, g, b, r, z, prior, noise]
    Ready compiled.module compiled.tables out.1 out.2.1 ∧
      Represent.borrowed out.1 out.2.1 (params out.2.2 t)
        ((v, R, g, b, r, z, prior, noise, t) : Arguments) ∧
      Represent.moves out.2.1 (params out.2.2 t)
        ((v, R, g, b, r, z, prior, noise, t) : Arguments) = [] ∧
      Fits v R g b r z prior noise ∧
      out.1.top.toNat = 4544 + 8 * (v.size + R.size + g.size + b.size + r.size + z.size +
        prior.size + noise.size) ∧
      out.1.top.toNat ≤ 6608 ∧
      out.2.1.memoryCap compiled.module 0 = 65535 ∧
      out.1.Within out.2.1 compiled.module 57280 :=
  hostCall_start velocity_ready initial_top initial_free initial_cap (by decide)
    v R g b r z prior noise t hsize

/-- The call of the export `velocity` on the arguments that `hostCall_start` places. -/
theorem hostCall_start_runs {heap : Heap} {store : Store Unit} {cap : ℕ}
    (hR : Ready compiled.module compiled.tables heap store) (htop : heap.top.toNat = 4096)
    (hfree : heap.free = []) (hcap : store.memoryCap compiled.module 0 = cap) (hpos : 0 < cap)
    (env : HostEnv Unit) (v R g b r z prior noise : Array Float) (t : Float)
    (hsize : v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
      noise.size ≤ 258) :
    let out := placeAll heap store [v, R, g, b, r, z, prior, noise]
    Runs false env compiled.module 50 out.2.1 (params out.2.2 t).reverse
      fun final values => ∃ heap' : Heap,
        Represent.owned heap' final values.reverse (velocity v R g b r z prior noise t) ∧
        Ready compiled.module compiled.tables heap' final ∧ heap'.top.toNat ≤ 63888 ∧
        (velocity v R g b r z prior noise t).spec v R g b r z prior noise t ∧
        ((velocity v R g b r z prior noise t).status = 0 →
          (posterior R g b r prior noise).PosDef) := by
  intro out
  obtain ⟨hReady, hArgs, hMoves, hFits, -, hTop, -, hWithin⟩ :=
    hostCall_start hR htop hfree hcap hpos v R g b r z prior noise t hsize
  obtain ⟨k, hexp, f, hcall⟩ := velocity_master
  obtain rfl := velocity_index k hexp
  refine (hcall env out.1 out.2.1 (params out.2.2 t)
    ((v, R, g, b, r, z, prior, noise, t) : Arguments)
    hReady hArgs (by rw [hMoves]; exact Separate.nil) (fun i _ => by rw [hMoves]; exact Apart.nil)
    hFits hWithin).mono ?_
  rintro final values ⟨heap', ⟨hf, hspec, hpd⟩, hOwned, hReady', htop', -⟩
  rw [hf] at hOwned hspec hpd
  have htop'' : heap'.top.toNat ≤ out.1.top.toNat + 57280 := htop'
  have hTop' : out.1.top.toNat ≤ 6608 := hTop
  exact ⟨heap', hOwned, hReady', by omega, hspec, hpd⟩

/-- The call of the export `velocity`, function 50, on the arguments placed in the store in which
`compiled.module` starts returns, without a trap, the words of `velocity v R g b r z prior noise t`,
which meets `Result.spec` and, with status 0, has a positive definite exact posterior.  The call
leaves a ready store whose `top` is at most 63,888. -/
theorem hostCall_runs (env : HostEnv Unit) (v R g b r z prior noise : Array Float) (t : Float)
    (hsize : v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
      noise.size ≤ 258) :
    let out := placeAll (initialHeap compiled.tables) compiled.module.initialStore
      [v, R, g, b, r, z, prior, noise]
    Runs false env compiled.module 50 out.2.1 (params out.2.2 t).reverse
      fun final values => ∃ heap' : Heap,
        Represent.owned heap' final values.reverse (velocity v R g b r z prior noise t) ∧
        Ready compiled.module compiled.tables heap' final ∧ heap'.top.toNat ≤ 63888 ∧
        (velocity v R g b r z prior noise t).spec v R g b r z prior noise t ∧
        ((velocity v R g b r z prior noise t).status = 0 →
          (posterior R g b r prior noise).PosDef) :=
  hostCall_start_runs velocity_ready initial_top initial_free initial_cap (by decide) env
    v R g b r z prior noise t hsize

/-- The call of the export `velocity` on arguments placed in any ready store with room for their
blocks and the 57,280 bytes of `velocity_master`, such as a store that earlier calls and releases
leave: the call returns the words of `velocity v R g b r z prior noise t` without a trap and raises
`top` by at most the blocks and 57,280 bytes.  The free list may hold blocks, so the placements
need not lie at `top`. -/
theorem hostCall_ready_runs {heap : Heap} {store : Store Unit}
    (hR : Ready compiled.module compiled.tables heap store) (env : HostEnv Unit)
    (v R g b r z prior noise : Array Float) (t : Float)
    (hroom : heap.Within store compiled.module
      (blockBytes [v, R, g, b, r, z, prior, noise] + 57280)) :
    let out := placeAll heap store [v, R, g, b, r, z, prior, noise]
    Runs false env compiled.module 50 out.2.1 (params out.2.2 t).reverse
      fun final values => ∃ heap' : Heap,
        Represent.owned heap' final values.reverse (velocity v R g b r z prior noise t) ∧
        Ready compiled.module compiled.tables heap' final ∧
        heap'.top.toNat ≤ heap.top.toNat + blockBytes [v, R, g, b, r, z, prior, noise] + 57280 ∧
        (velocity v R g b r z prior noise t).spec v R g b r z prior noise t ∧
        ((velocity v R g b r z prior noise t).status = 0 →
          (posterior R g b r prior noise).PosDef) := by
  intro out
  obtain ⟨hReady, hPlaced⟩ :=
    placeAll_ready hR _ (hroom.mono (Nat.le_add_right _ _))
  have hCapEq : out.2.1.memoryCap compiled.module 0 = store.memoryCap compiled.module 0 :=
    Verified.Examples.HostArrays.memoryCap_congr hPlaced.caps _ 0
  have hWithin : out.1.Within out.2.1 compiled.module 57280 :=
    hroom.after hPlaced.top hCapEq
  have hW := hroom
  unfold Heap.Within at hW
  have hCap := hR.2.1
  have hb : blockBytes [v, R, g, b, r, z, prior, noise] =
      448 + 8 * (v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
        noise.size) := by
    simp only [blockBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hFits : Fits v R g b r z prior noise := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨k, hexp, f, hcall⟩ := velocity_master
  obtain rfl := velocity_index k hexp
  refine (hcall env out.1 out.2.1 (params out.2.2 t)
    ((v, R, g, b, r, z, prior, noise, t) : Arguments) hReady (borrowed_args t hPlaced.arrays)
    (by rw [moves_args]; exact Separate.nil) (fun i _ => by rw [moves_args]; exact Apart.nil)
    hFits hWithin).mono ?_
  rintro final values ⟨heap', ⟨hf, hspec, hpd⟩, hOwned, hReady', htop', -⟩
  rw [hf] at hOwned hspec hpd
  have htop'' : heap'.top.toNat ≤ out.1.top.toNat + 57280 := htop'
  have hT : out.1.top.toNat ≤ heap.top.toNat + blockBytes [v, R, g, b, r, z, prior, noise] :=
    hPlaced.top
  exact ⟨heap', hOwned, hReady', by omega, hspec, hpd⟩

/-- The host's calls of function 0, the export `alloc`, one for each array of `as` in order:
each call starts from the store that the earlier placements leave, returns the address of its
placement, and leaves the store into which the host's writes give the placement's store. -/
def AllocCalls (m : Module) (env : HostEnv Unit) : Heap → Store Unit → List (Array Float) → Prop
  | _, _, [] => True
  | heap, store, a :: as =>
    Runs false env m 0 store [.i64 (arrayBytes a.size)] (fun final out =>
        final = heap.allocateStore store (allocSize (arrayBytes a.size)) 1 ∧
          out = [.i64 (place heap store (a.map Float.toBits)).ptr] ∧
          writeArray final (place heap store (a.map Float.toBits)).ptr (a.map Float.toBits) =
            (place heap store (a.map Float.toBits)).store) ∧
      AllocCalls m env (place heap store (a.map Float.toBits)).heap
        (place heap store (a.map Float.toBits)).store as

/-- In a module with the runtime, from a heap with room for the blocks within the cap, the host's
calls of `alloc` return as `AllocCalls` states. -/
theorem allocCalls_of {m : Module} (hm : Verified.Runtime m) (env : HostEnv Unit) :
    ∀ (as : List (Array Float)) {heap : Heap} {store : Store Unit}, heap.At store →
      store.memoryCap m 0 ≤ 65535 → heap.Within store m (blockBytes as) →
      AllocCalls m env heap store as
  | [], _, _, _, _, _ => trivial
  | a :: as, heap, store, hAt, hCap, hroom => by
    have hW := hroom
    unfold Heap.Within at hW
    rw [blockBytes_cons] at hW
    have hsize : a.size < 536870912 := by omega
    have hs : (a.map Float.toBits).size = a.size := Array.size_map ..
    have hNeed : (allocSize (arrayBytes a.size)).toNat = 8 * (a.size + 1) := by
      rw [allocSize_arrayBytes hsize, arrayBytes_toNat hsize]
    have hFits : heap.Fits (allocSize (arrayBytes (a.map Float.toBits).size)) :=
      fits_of_room (by rw [need_toNat a hsize]; omega)
    have hA := place_newArray hAt hFits (by rw [hs]; omega)
    have hT := place_top (store := store) hFits (by rw [hs]; omega)
    rw [hs] at hT
    have hCapA : (place heap store (a.map Float.toBits)).store.memoryCap m 0 =
        store.memoryCap m 0 := Verified.Examples.HostArrays.memoryCap_congr hA.caps m 0
    rw [blockBytes_cons] at hroom
    refine ⟨?_, allocCalls_of hm env as hA.at_ (by rw [hCapA]; exact hCap)
      (hroom.after (c1 := 8 * a.size + 56) hT hCapA)⟩
    have call := alloc_spec_runs false hm.memory32 hm.imports hm.alloc env heap store
      (arrayBytes a.size) hAt (by rw [arrayBytes_toNat hsize]; omega) hCap
      fun _ => Heap.Within.room (by unfold Heap.Within; rw [hNeed]; omega) hCap
    refine call.mono ?_
    rintro final out ⟨-, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [place, hs]

/-- On the store in which `compiled.module` starts, function 0 is the module's first export named
`alloc`, and the host's eight calls of it for arrays of at most 258 elements in total return as
`AllocCalls` states.  The placements of these calls are those of `hostCall_initial`. -/
theorem allocCalls_initial (env : HostEnv Unit) (v R g b r z prior noise : Array Float)
    (hsize : v.size + R.size + g.size + b.size + r.size + z.size + prior.size + noise.size ≤ 258) :
    compiled.module.exports.find? (·.name == "alloc") = some { name := "alloc", funcIdx := 0 } ∧
      AllocCalls compiled.module env (initialHeap compiled.tables) compiled.module.initialStore
        [v, R, g, b, r, z, prior, noise] := by
  have hm : Verified.Runtime compiled.module :=
    selectExports_runtime compiled.program compiled.tables compiled.wrappers compiled.literalPool 1
      ["velocity"]
  refine ⟨(selectExports_alloc_export compiled.program compiled.tables compiled.wrappers
      compiled.literalPool 1 ["velocity"]).1,
    allocCalls_of (m := compiled.module) hm env _ velocity_ready.1 (by rw [initial_cap]) ?_⟩
  unfold Heap.Within
  rw [initial_cap, initial_top]
  simp only [blockBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- `hostCall_initial` holds for the sizes of a valid call, whose 258 elements give
`top = 6608`. -/
example (v R g b r z prior noise : Array Float) (t : Float) (hv : v.size = 3) (hR : R.size = 9)
    (hg : g.size = 3) (hb : b.size = 3) (hr : r.size = 3) (hz : z.size = 3)
    (hp : prior.size = 225) (hn : noise.size = 9) :
    (placeAll (initialHeap compiled.tables) compiled.module.initialStore
      [v, R, g, b, r, z, prior, noise]).1.top.toNat = 6608 := by
  rw [(hostCall_initial v R g b r z prior noise t (by omega)).2.2.2.2.1]
  omega

end Imu.Host
