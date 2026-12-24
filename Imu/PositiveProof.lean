module

public import Imu.Positive
public import Imu.ObservationProof
public import LeanExe.Dialect.ArrayLemmas
public import Demos.Gate.GateSoundness

@[expose] public section

/-! Soundness of `Imu.positive`.  The in-place elimination of `Imu.Positive.pivotStep` computes the
status and the matrix of `Demos.Gate.eliminate`, whose right side it never forms, so
`Demos.Gate.eliminate_inv` gives positive pivots of the real matrix, and with the symmetry that
`Demos.Gate.symmetric_sound` gives, `Demos.Gate.Model.posDef_of_pivots` gives its positive
definiteness. -/

namespace Imu
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric Matrix
open CodeLib.IEEE64 (Finite value)

namespace Positive

/-- A loop whose step commutes with `g` on the states of an invariant `Q` computes `g` of the
loop of the other step. -/
theorem loop_view {α β : Type} {n : UInt64} {f : UInt64 → β → β} {h : UInt64 → α → α}
    (g : α → β) (Q : α → Prop) {x : α} (hx : Q x)
    (hq : ∀ k, k < n.toNat → ∀ s, Q s → Q (h (UInt64.ofNat k) s))
    (hc : ∀ k, k < n.toNat → ∀ s, Q s → f (UInt64.ofNat k) (g s) = g (h (UInt64.ofNat k) s)) :
    LeanExe.loop n (g x) f = g (LeanExe.loop n x h) := by
  unfold LeanExe.loop
  suffices H : ∀ m, m ≤ n.toNat →
      Nat.fold m (fun i _ s => f (UInt64.ofNat i) s) (g x) =
        g (Nat.fold m (fun i _ s => h (UInt64.ofNat i) s) x) ∧
      Q (Nat.fold m (fun i _ s => h (UInt64.ofNat i) s) x) from (H _ le_rfl).1
  intro m
  induction m with
  | zero => intro _; simpa using hx
  | succ m ih =>
    intro hm
    obtain ⟨e, q⟩ := ih (by omega)
    rw [Nat.fold_succ, Nat.fold_succ, e]
    exact ⟨hc m (by omega) _ q, hq m (by omega) _ q⟩

/-- The status and the matrix of an elimination state. -/
def view (e : Elim) : Bool × Array Interval := (e.status == 0, e.a)

theorem ext_get {a b : Array Interval} (hs : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b :=
  Array.ext hs fun i h1 h2 => by
    have := h i h1
    rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

private theorem dd_toNat {d : UInt64} (hd : d.toNat ≤ 15) :
    (d * d).toNat = d.toNat * d.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by nlinarith)]

/-- The in-place step equals the matrix that `elimStep` builds from the same array. -/
theorem update_eq {m : Array Interval} {d k : UInt64} (p : Interval) (hd : d.toNat ≤ 15)
    (hk : k.toNat < d.toNat) (hm : m.size = d.toNat * d.toNat) :
    trailingUpdate m d k p = LeanExe.build (d * d) fun t =>
      if k < t / d && k < t % d then
        sub m[t.toNat]! (mul (div m[(t / d * d + k).toNat]! p) m[(t % d * d + k).toNat]!)
      else m[t.toNat]! := by
  set F : UInt64 → Interval := fun t =>
    if k < t / d && k < t % d then
      sub m[t.toNat]! (mul (div m[(t / d * d + k).toNat]! p) m[(t % d * d + k).toNat]!)
    else m[t.toNat]! with hF
  have hdd := dd_toNat hd
  have hdpos : 0 < d.toNat := by omega
  have hd64 : d.toNat ≤ 64 := by omega
  have toN : ∀ u < d.toNat * d.toNat, (UInt64.ofNat u).toNat = u :=
    fun u hu => Demos.Gate.ofNat_toNat (by nlinarith)
  have cond : ∀ u < d.toNat * d.toNat,
      ((k < UInt64.ofNat u / d && k < UInt64.ofNat u % d) = true ↔
        k.toNat < u / d.toNat ∧ k.toNat < u % d.toNat) := by
    intro u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
      UInt64.toNat_mod, toN u hu]
  have rowIdx : ∀ u < d.toNat * d.toNat,
      (UInt64.ofNat u / d * d + k).toNat = u / d.toNat * d.toNat + k.toNat := by
    intro u hu
    have hq : (UInt64.ofNat u / d).toNat < d.toNat := by
      rw [UInt64.toNat_div, toN u hu]; exact Nat.div_lt_of_lt_mul hu
    rw [Demos.Gate.word_index hd64 hq hk, UInt64.toNat_div, toN u hu]
  have colIdx : ∀ u < d.toNat * d.toNat,
      (UInt64.ofNat u % d * d + k).toNat = u % d.toNat * d.toNat + k.toNat := by
    intro u hu
    have hr : (UInt64.ofNat u % d).toNat < d.toNat := by
      rw [UInt64.toNat_mod, toN u hu]; exact Nat.mod_lt _ hdpos
    rw [Demos.Gate.word_index hd64 hr hk, UInt64.toNat_mod, toN u hu]
  have column : ∀ u < d.toNat * d.toNat, u % d.toNat = k.toNat →
      F (UInt64.ofNat u) = m[u]! := by
    intro u hu hc
    simp only [hF]
    rw [ite_eq_right (fun c => by have := (cond u hu).mp c; omega), toN u hu]
  have inv := LeanExe.Dialect.loop_induction (n := d * d) (init := m)
    (f := fun t (m : Array Interval) =>
      if k < t / d && k < t % d then
        m.set! t.toNat
          (sub m[t.toNat]! (mul (div m[(t / d * d + k).toNat]! p) m[(t % d * d + k).toNat]!))
      else m)
    (P := fun n cur => cur.size = d.toNat * d.toNat ∧
      ∀ u < d.toNat * d.toNat, cur[u]! = if u < n then F (UInt64.ofNat u) else m[u]!)
    ⟨hm, fun u _ => by simp⟩ (by
      intro n cur hn ⟨hs, hc⟩
      rw [hdd] at hn
      have hT := toN n hn
      have keep : ∀ u < d.toNat * d.toNat, u % d.toNat = k.toNat → cur[u]! = m[u]! := by
        intro u hu hmod
        rw [hc u hu]
        split
        · exact column u hu hmod
        · rfl
      have hi := Nat.div_lt_of_lt_mul hn
      have hj := Nat.mod_lt n hdpos
      have ri : n / d.toNat * d.toNat + k.toNat < d.toNat * d.toNat := by nlinarith
      have ci : n % d.toNat * d.toNat + k.toNat < d.toNat * d.toNat := by nlinarith
      have rk : (n / d.toNat * d.toNat + k.toNat) % d.toNat = k.toNat :=
        Demos.Gate.index_mod hk
      have ck : (n % d.toNat * d.toNat + k.toNat) % d.toNat = k.toNat :=
        Demos.Gate.index_mod hk
      split
      · rename_i hcond
        refine ⟨by rw [Array.size_set!, hs], fun u hu => ?_⟩
        rw [LeanExe.Dialect.get_set _ _ _ _ (by rw [hs, hT]; exact hn), hT]
        by_cases hun : u = n
        · subst hun
          rw [ite_eq_left (by omega), rowIdx u hu, colIdx u hu, keep _ ri rk, keep _ ci ck,
            hc u hu, ite_eq_right (by omega)]
          simp only [hF]
          rw [ite_eq_left hcond, rowIdx u hu, colIdx u hu, hT]
          exact (ite_eq_left (Nat.lt_succ_self u)).symm
        · rw [ite_eq_right hun, hc u hu]
          by_cases hlt : u < n
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      · rename_i hcond
        refine ⟨hs, fun u hu => ?_⟩
        rw [hc u hu]
        by_cases hun : u = n
        · subst hun
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [hF]
          rw [ite_eq_right hcond, hT]
        · by_cases hlt : u < n
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)])
  obtain ⟨hs, hc⟩ := inv
  unfold trailingUpdate
  refine ext_get (by rw [hs, LeanExe.Dialect.build_size, hdd]) fun u hu => ?_
  rw [hs] at hu
  rw [hc u hu, ite_eq_left (by rw [hdd]; exact hu),
    LeanExe.Dialect.build_get (show u < (d * d).toNat by rw [hdd]; exact hu)]

/-- One pivot of `pivot` is one step of `elimStep` on the status and the matrix. -/
theorem pivot_view {d k : UInt64} {e : Elim} (hd : d.toNat ≤ 15) (hk : k.toNat < d.toNat)
    (ha : e.a.size = d.toNat * d.toNat) : pivotStep d k (view e) = view (elimStep d k e) := by
  unfold pivotStep view elimStep
  by_cases hs : e.status = 0
  · by_cases hp : (e.a[(k * d + k).toNat]!.status == 0 && 0.0 < e.a[(k * d + k).toNat]!.lo) = true
    · simp only [hs, beq_self_eq_true, ite_true, hp]
      rw [update_eq _ hd hk ha]
    · simp only [hs, beq_self_eq_true, ite_true, hp, Bool.false_eq_true, ite_false]
      rfl
  · have hs' : (e.status == 0) = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ite_false]

theorem elimStep_size {d k : UInt64} {e : Elim} (hd : d.toNat ≤ 15)
    (ha : e.a.size = d.toNat * d.toNat) : (elimStep d k e).a.size = d.toNat * d.toNat := by
  unfold elimStep
  by_cases hs : (e.status == 0) = true
  · by_cases hp : (e.a[(k * d + k).toNat]!.status == 0 && 0.0 < e.a[(k * d + k).toNat]!.lo) = true
    · simp only [hs, hp, ite_true, LeanExe.Dialect.build_size, dd_toNat hd]
    · simp only [hs, hp, ite_true, Bool.false_eq_true, ite_false]
      exact ha
  · simp only [hs, Bool.false_eq_true, ite_false]
    exact ha

/-- The pivots of `positive` are those of `Demos.Gate.eliminate` with any right side. -/
theorem loop_eq {a : Array Float} {d : UInt64} (nu : Array Float) (hd : d.toNat ≤ 15) :
    LeanExe.loop d (true, Observation.points a (d * d)) (fun k s => pivotStep d k s) =
      view (Demos.Gate.eliminate a nu d) := by
  unfold Demos.Gate.eliminate
  have hx : (true, Observation.points a (d * d)) =
      view ⟨0, LeanExe.build (d * d) fun t => point a[t.toNat]!,
        LeanExe.build d fun i => point nu[i.toNat]!, point 0.0⟩ := rfl
  rw [hx]
  refine loop_view view (fun e => e.a.size = d.toNat * d.toNat) ?_ ?_ ?_
  · simp only [LeanExe.Dialect.build_size, dd_toNat hd]
  · intro _ _ _ he
    exact elimStep_size hd he
  · intro k hk _ he
    exact pivot_view hd (by rw [Demos.Gate.ofNat_toNat (by omega)]; exact hk) he

end Positive

/-- An accepted `positive a d` has `1 ≤ d ≤ 15`, exactly `d·d` entries, all finite, and a real
matrix of their values that is symmetric and positive definite. -/
theorem positive_sound {a : Array Float} {d : UInt64} (hsz : a.size < 2 ^ 64)
    (h : positive a d = true) :
    1 ≤ d.toNat ∧ d.toNat ≤ 15 ∧ a.size = d.toNat * d.toNat ∧
      (∀ t < a.size, Finite (a[t]!).toBits) ∧
      (Observation.mat d.toNat d.toNat a)ᵀ = Observation.mat d.toNat d.toNat a ∧
      (Observation.mat d.toNat d.toNat a).PosDef := by
  unfold positive at h
  by_cases g1 : (1 ≤ d && d ≤ 15 && a.size.toUInt64 == d * d) = true
  · rw [ite_eq_left g1] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g1
    obtain ⟨⟨g1a, g1b⟩, g1c⟩ := g1
    have h1 : 1 ≤ d.toNat := UInt64.le_iff_toNat_le.mp g1a
    have h15 : d.toNat ≤ 15 := UInt64.le_iff_toNat_le.mp g1b
    have hdd := Positive.dd_toNat h15
    have hsize : a.size = d.toNat * d.toNat := by
      have := congrArg UInt64.toNat g1c
      rwa [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hsz, hdd] at this
    by_cases g2 : (Demos.Gate.allFinite a (d * d) && Demos.Gate.symmetric a d) = true
    · rw [ite_eq_left g2] at h
      simp only [Bool.and_eq_true] at g2
      have hfin : ∀ t < d.toNat * d.toNat, Finite (a[t]!).toBits := by
        have := Demos.Gate.allFinite_sound g2.1
        rwa [hdd] at this
      have hsym := Demos.Gate.symmetric_sound (by omega) hfin g2.2
      rw [Positive.loop_eq #[] h15] at h
      have hst : (Demos.Gate.eliminate a #[] d).status = 0 := by
        simpa [Positive.view] using h
      obtain ⟨-, -, -, -, -, hpiv⟩ := Demos.Gate.eliminate_inv (s := a) (nu := #[]) (by omega) hst
      have hpd := Demos.Gate.Model.posDef_of_pivots hsym hpiv
      have heq : Demos.Gate.Model.toMatrix d.toNat (Demos.Gate.matOf a d.toNat) =
          Observation.mat d.toNat d.toNat a := by
        ext i j
        simp [Demos.Gate.Model.toMatrix, Demos.Gate.matOf, Observation.mat,
          Library.Numerics.Filters.Kalman.realOf, Nat.mul_comm]
      rw [heq] at hpd
      refine ⟨h1, h15, hsize, by rwa [hsize], ?_, hpd⟩
      rw [← heq]
      ext i j
      simp only [transpose_apply, Demos.Gate.Model.toMatrix, of_apply]
      exact hsym j i
    · rw [ite_eq_right g2] at h
      exact absurd h (by decide)
  · rw [ite_eq_right g1] at h
    exact absurd h (by decide)

end Imu
