module

public import Imu.Host
public import Imu.NativeMemory
public import LeanExe.Native.Proof.Init

@[expose] public section

namespace Imu.Native
open Wasm Verified LeanExe.Pipeline LeanExe.Native LClight

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

def inputTypes : List VT := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .f64]
def outputTypes : List VT := [.i64, .i64, .f64, .f64, .i64, .i64]

theorem velocity_signature :
    compiled.module.funcs[50]?.bind signatureOf = some (inputTypes, outputTypes) := by
  rw [compiled.module_eq_stated]
  decide +kernel

def initial : Store Unit := nativeStore compiled.module 1

theorem ready : Ready compiled.module compiled.tables (initialHeap compiled.tables) initial := by
  have h := velocity_ready.1
  exact ⟨⟨h.globals, h.freeList, h.base, h.top, h.pages, h.above, h.below⟩,
    show 1 ≤ 65535 by decide, fun _ hk => by simp [compiled.tables] at hk⟩

noncomputable def environment : Env := envOf compiled.translation compiled.module.globals.length 1

open Verified.Examples.HostArrays (place place_bump arrayBytes)
open Imu.Host

private theorem alloc_signature :
    compiled.module.funcs[0]?.bind signatureOf = some ([.i64], [.i64]) := by
  rw [compiled.module_eq_stated]
  decide +kernel

private theorem translated (k : ℕ) (hk : k = 0 ∨ k = 50) : k ∈ compiled.translation.funcs := by
  rcases hk with rfl | rfl <;>
    exact translate_mem_funcs compiled.translation_eq compiled.translation_funcs (by decide)

/-- One call of function `k` in the translated program's own global environment. -/
def Call (A : Archi) (X : ExtSem) (k : ℕ) (m : mem) (args : List val)
    (m' : mem) (result : val) : Prop :=
  ∃ fd tr, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ compiled.translation.cprogram.prog_defs ∧
    eval_funcall A X environment.ge m (.Internal fd) args tr m' result

variable {A : Archi} {X : ExtSem} {m : mem} {s : Store Unit} {args : List Value}
  {env : HostEnv Unit}

private theorem call_of_runs {k : ℕ} {ps rs : List VT} {P : Store Unit → List Value → Prop}
    (hE : EnvOk environment) (hk : k = 0 ∨ k = 50)
    (sig : compiled.module.funcs[k]?.bind signatureOf = some (ps, rs))
    (hrun : Runs false env compiled.module k s args.reverse P)
    (hl : args.length = ps.length) (ht : AllHas ps args)
    (hm : StoreRel A environment s m) (hz : StatusRel A environment m 0) :
    ∃ m' res final vs, Call A X k m (args.map cval) m' res ∧
      StoreRel A environment final m' ∧ StatusRel A environment m' 0 ∧
      P final vs ∧ ResultRel A environment rs vs [] res m' := by
  have hs : ∀ g, compiled.module.funcs[k]? = some g → signatureOf g = some (ps, rs) := by
    intro fn he
    rw [he, Option.bind_some] at sig
    exact sig
  obtain ⟨fd, hf⟩ := translate_funcs compiled.translation_eq (translated k hk)
  have hg : environment.globals.length = compiled.module.globals.length := by
    simp only [environment, envOf, List.length_map, List.length_range]
  have len : args.reverse.length = ps.length := by rw [List.length_reverse, hl]
  have typed : ArgsTyped ps args.reverse :=
    ⟨len.ge, by rw [List.take_of_length_le len.le, List.reverse_reverse]; exact ht⟩
  obtain ⟨tr, m', res, final, h, hr, ok | fail⟩ :=
    LeanExe.Native.Runs.native (X := X) compiled.translation_eq hE hg rfl (le_refl _)
      (funcs_found compiled.translation_eq) hf hs hrun typed hm hz
  · obtain ⟨hz', vs, hp, hv⟩ := ok
    rw [argVals, List.take_of_length_le len.le, List.reverse_reverse] at h
    rw [List.drop_eq_nil_of_le len.le] at hv
    exact ⟨m', res, final, vs, ⟨fd, tr, hf, h⟩, hr, hz', hp, hv⟩
  · cases fail.1

/-- An allocator call and the checked memory stores of each array, in input order. -/
inductive Inputs (width : StoreWidth) (A : Archi) (X : ExtSem) :
    mem → List (Array Float) → List UInt64 → mem → Prop
  | nil (m : mem) : Inputs width A X m [] [] m
  | cons {m m₁ m₂ final : mem} {p : UInt64} {ps : List UInt64}
      {a : Array Float} {as : List (Array Float)}
      (alloc : Call A X 0 m [.Vlong (arrayBytes a.size)] m₁ (.Vlong p))
      (written : write width A environment m₁ p (a.map Float.toBits) = some m₂)
      (rest : Inputs width A X m₂ as ps final) : Inputs width A X m (a :: as) (p :: ps) final

theorem place_inputs (width : StoreWidth) (hE : EnvOk environment) (X : ExtSem) :
    ∀ (as : List (Array Float)) {heap : Heap} {s : Store Unit} {m : mem},
      AllocCalls compiled.module env heap s as → heap.free = [] → heap.top.toNat % 8 = 0 →
      heap.top.toNat + blockBytes as ≤ 65536 → StoreRel A environment s m →
      StatusRel A environment m 0 →
      let out := placeAll heap s as
      ∃ m', Inputs width A X m as out.2.2 m' ∧ StoreRel A environment out.2.1 m' ∧
        StatusRel A environment m' 0
  | [], _, _, m, _, _, _, _, hm, hz => ⟨m, .nil m, hm, hz⟩
  | a :: as, heap, s, m, calls, free, aligned, room, hm, hz => by
    rw [blockBytes_cons] at room
    unfold AllocCalls at calls
    obtain ⟨m₁, res, st, vs, hcall, hr, hz₁, ⟨_, hout, hw⟩, hv⟩ :=
      call_of_runs (X := X) (args := [.i64 (arrayBytes a.size)]) hE (.inl rfl)
        alloc_signature calls.1 rfl ⟨rfl, trivial⟩ hm hz
    obtain ⟨w, he, _, hres⟩ := hv
    rw [hout] at he
    cases he
    subst res
    have size : (a.map Float.toBits).size = a.size := Array.size_map ..
    obtain ⟨hp, ht, hf⟩ := place_bump (store := s) (ws := a.map Float.toBits)
      free (by omega)
    obtain ⟨m₂, hw₂, hr₂, hz₂⟩ := write_rel width hE hr hz₁ (place heap s (a.map Float.toBits)).ptr
      (a.map Float.toBits) (by change _ ≤ 65536; omega) (by omega) (by omega)
    rw [hw] at hr₂
    obtain ⟨last, hrest, hfinal, hz'⟩ := place_inputs width hE X as calls.2 hf
      (by omega) (by omega) hr₂ hz₂
    exact ⟨last, .cons hcall hw₂ hrest, hfinal, hz'⟩

private theorem typed_params (ps : List UInt64) (t : Float) (len : ps.length = 8) :
    AllHas inputTypes (params ps t) := by
  have h (xs : List UInt64) :
      AllHas (xs.map (fun _ => VT.i64) ++ [.f64]) (params xs t) := by
    induction xs with
    | nil => exact ⟨rfl, trivial⟩
    | cons x xs ih => exact ⟨rfl, ih⟩
  have e : ps.map (fun _ => VT.i64) ++ [.f64] = inputTypes := by
    rw [List.map_const', len]
    rfl
  rw [← e]
  exact h ps

private theorem places_length (as : List (Array Float)) (heap : Heap) (s : Store Unit) :
    (placeAll heap s as).2.2.length = as.length := by
  induction as generalizing heap s with
  | nil => rfl
  | cons a as ih => simp only [placeAll, List.length_cons, ih]

private theorem one_page {heap : Heap} (hm : StoreRel A environment s m)
    (hr : Ready compiled.module compiled.tables heap s) : s.mem.pages = 1 := by
  have h : s.mem.pages ≤ 1 := hm.2.le_cap
  have := hr.1.top
  have := hr.1.base
  omega

/-- From the initial memory of the one-page translation, Clight admits the calls of
`lx_init`, the eight allocations with intervening length and element stores, and the
velocity update.  Each word uses one 64-bit store or eight successive byte stores.
The result globals and array memory represent the Lean return value before release. -/
theorem velocity_native (A : Archi) (X : ExtSem) (width : StoreWidth)
    (v R g b r z prior noise : Array Float) (t : Float)
    (size : v.size + R.size + g.size + b.size + r.size + z.size + prior.size +
      noise.size ≤ 258) :
    let y := velocity v R g b r z prior noise t
    ∃ m₀ m₁ init ps m₂ m₃ result final vs, ∃ heap' : Heap,
      init_mem A compiled.translation.cprogram = some m₀ ∧
      (initId, globdef.Gfun (fundef.Internal init)) ∈ compiled.translation.cprogram.prog_defs ∧
      eval_funcall A X environment.ge m₀ (.Internal init) [] E0 m₁ .Vundef ∧
      Inputs width A X m₁ [v, R, g, b, r, z, prior, noise] ps m₂ ∧
      Call A X 50 m₂ ((params ps t).map cval) m₃ result ∧
      StatusRel A environment m₃ 0 ∧ StoreRel A environment final m₃ ∧
      ResultRel A environment outputTypes vs [] result m₃ ∧
      Ready compiled.module compiled.tables heap' final ∧
      Represent.owned heap' final vs.reverse y ∧
      final.mem.pages = 1 ∧ heap'.top.toNat ≤ 63888 ∧
      y.spec v R g b r z prior noise t ∧
      (y.status = 0 → (posterior R g b r prior noise).PosDef) := by
  intro y
  obtain ⟨decl, m₀, _, hinit, hE, hfd, start⟩ := lx_init_correct compiled.translation_eq A
  obtain ⟨m₁, boot, hst, hz⟩ := start X
  let as := [v, R, g, b, r, z, prior, noise]
  let out := placeAll (initialHeap compiled.tables) initial as
  have hcap : initial.memoryCap compiled.module 0 = 1 := rfl
  have hr : (initialHeap compiled.tables).top.toNat + blockBytes as ≤ 65536 := by
    unfold as
    rw [initial_top, inputBytes]
    omega
  have runtime : Verified.Runtime compiled.module :=
    Verified.Examples.HostArrays.selectExports_runtime compiled.program compiled.tables
      compiled.wrappers compiled.literalPool 1 ["velocity"]
  have allocs := allocCalls_of runtime {} as ready.1 ready.2.1
    (by unfold Heap.Within; rw [hcap]; exact hr)
  obtain ⟨m₂, placed, hr₂, hz₂⟩ := place_inputs width hE X as allocs initial_free
    (by rw [initial_top]) hr hst hz
  have run := hostCall_start_runs ready initial_top hcap (by decide)
    {} v R g b r z prior noise t size
  have hp : out.2.2.length = 8 := places_length as _ _
  have hl : (params out.2.2 t).length = inputTypes.length := by
    simp only [params, List.length_append, List.length_map, hp]
    rfl
  obtain ⟨m₃, res, final, vs, call, mem₃, hz₃, ⟨heap', hv, ready', top, spec, pd⟩, result⟩ :=
    call_of_runs (X := X) (args := params out.2.2 t) hE (.inr rfl) velocity_signature
      run hl (typed_params _ _ hp) hr₂ hz₂
  exact ⟨m₀, m₁, _, out.2.2, m₂, m₃, res, final, vs, heap', hinit, hfd, boot, placed, call,
    hz₃, mem₃, result, ready', hv, one_page mem₃ ready', top, spec, pd⟩

#print axioms velocity_native

end Imu.Native
