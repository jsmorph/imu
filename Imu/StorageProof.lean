module

public import Imu.Storage
public import Imu.RowBound

@[expose] public section
namespace Imu.Storage
open Observation LeanExe.Dialect Matrix
open Library.Numerics.Interval
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open CodeLib.IEEE64 (Finite)

set_option exponentiation.threshold 4096

theorem range_index : ∀ (i j : Fin 15),
    15 * i.val + j.val < (225 : UInt64).toNat ∧
    (15 * i.val + j.val).toUInt64 / 15 = ix i ∧
    (15 * i.val + j.val).toUInt64 % 15 = ix j ∧
    (15 * ix i + ix j).toNat = 15 * i.val + j.val := by decide +kernel

theorem to_index : ∀ (i : Fin 15), (ix i).toNat = i.val := by decide +kernel

theorem all_ok {a : Array Interval} {n : UInt64} (ok : all a n = true)
    {i : ℕ} (h : i < n.toNat) : a[i]!.status = 0 := by
  have h' := loop_and_iff.mp ok i h
  rwa [UInt64.toNat_ofNat_of_lt' (h.trans n.toNat_lt_size), beq_iff_eq] at h'

theorem within_ok {a : Array Interval} {n : UInt64} {limit : Float} (ok : within a n limit = true)
    {i : ℕ} (h : i < n.toNat) : a[i]!.hi ≤ limit := by
  have h' := loop_and_iff.mp ok i h
  rwa [UInt64.toNat_ofNat_of_lt' (h.trans n.toNat_lt_size), decide_eq_true_eq] at h'

theorem upper {a : Array Interval} {n : UInt64} {t : Float} {x : ℝ}
    (ok : all a n = true) (bound : within a n t = true) (ht : Finite t.toBits)
    {i : ℕ} (h : i < n.toNat) (hx : Encloses a[i]! x) : x ≤ realOf t := by
  have c := hx (all_ok ok h)
  exact c.2.2.2.2.trans ((le_iff_value c.2.2.1 ht).mp (within_ok bound h))

theorem parameters_ok {s : Array Float} {limit : Float} (fit : s.size < 2 ^ 64)
    (ok : parameters s limit = true) :
    (∀ i : Fin 15, 0 < realOf s[i.val]!) ∧ Finite limit.toBits ∧
    0 ≤ realOf limit ∧ realOf limit < 1 := by
  unfold parameters at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨f, l⟩, lo⟩, hi⟩ := h
    have hl := (finite_iff _).mp l
    have h0 := (le_iff_value zero_lit_value.1 hl).mp (of_decide_eq_true lo)
    have h1 := (lt_iff_value hl one_value.1).mp (of_decide_eq_true hi)
    rw [zero_lit_value.2] at h0
    rw [one_value.2] at h1
    refine ⟨fun i => ?_, hl, h0, h1⟩
    have hi := loop_and_iff.mp ok i.val i.isLt
    rw [show (UInt64.ofNat i.val).toNat = i.val from to_index i, decide_eq_true_eq] at hi
    have := (lt_iff_value zero_lit_value.1 ((sizedFinite_sound fit f).2 _ i.isLt)).mp hi
    rwa [zero_lit_value.2] at this
  next => contradiction

theorem endpoints_cover {lo hi : Array Float} {n : UInt64} {i : ℕ} {x : ℝ}
    (h : i < n.toNat) (hl : realOf lo[i]! ≤ x) (hh : x ≤ realOf hi[i]!) :
    Encloses (endpoints lo hi n)[i]! x := by
  unfold endpoints
  rw [build_get h, UInt64.toNat_ofNat_of_lt' (h.trans n.toNat_lt_size)]
  exact fun ok => (make_sound ok).2.2.2 _ hl hh

theorem dotRows_cover {a b : Array Interval} {A B : Covariance}
    (ha : Covers a A) (hb : Covers b B) : Covers (dotRows a b) (A * Bᵀ) := by
  intro i j
  obtain ⟨h, r, c, _⟩ := range_index i j
  unfold dotRows
  rw [build_get h, r, c, Matrix.mul_apply]
  refine sum_encloses (n := 15) _ _ fun k => ?_
  rw [(range_index i k).2.2.2, (range_index j k).2.2.2]
  exact encloses_mul (ha i k) (hb j k)

theorem transform_cover (t p : Array Float) (hp : (mat 15 15 p)ᵀ = mat 15 15 p) :
    Covers (transform t p) (mat 15 15 t * mat 15 15 p * (mat 15 15 t)ᵀ) := by
  have h := dotRows_cover (dotRows_cover (points_prior t) (points_prior p)) (points_prior t)
  rwa [hp] at h

theorem entry_cover {a : Array Interval} {P : Covariance} (h : Covers a P)
    (sym : Pᵀ = P) (i j : Fin 15) : Encloses (entry a (ix i) (ix j)) (P i j) := by
  unfold entry
  split
  · rw [(range_index j i).2.2.2, show P i j = P j i by rw [← transpose_apply P j i, sym]]
    exact h j i
  · rw [(range_index i j).2.2.2]
    exact h i j

noncomputable def mid (a : Array Interval) : Covariance :=
  fun i j => realOf (center (entry a (ix i) (ix j)))

theorem mid_symmetric (a : Array Interval) : (mid a)ᵀ = mid a := by
  ext i j
  rw [transpose_apply]
  unfold mid entry
  simp only [UInt64.lt_iff_toNat_lt, to_index]
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · rw [ite_eq_right (not_lt.mpr lt.le), ite_eq_left lt]
  · rw [Fin.ext eq]
  · rw [ite_eq_left gt, ite_eq_right (not_lt.mpr gt.le)]

noncomputable def allowance (s : Array Float) (a : Array Interval) (P : Covariance)
    (i : Fin 15) : ℝ :=
  mid a i i + realOf s[i.val]! * ∑ j, |P i j - mid a i j| / realOf s[j.val]!

theorem diagonal_cover {a : Array Interval} {P : Covariance} (h : Covers a P)
    (sym : Pᵀ = P) (s : Array Float) (i : Fin 15) :
    Encloses (diagonal a s)[i.val]! (allowance s a P i) := by
  unfold diagonal allowance
  rw [build_get (show i.val < (15 : UInt64).toNat from i.isLt), to_index]
  refine encloses_add (binary64_laws.pt _) (encloses_mul (binary64_laws.pt _)
    (sum_encloses (n := 15) _ _ fun j => ?_))
  rw [to_index]
  exact encloses_div (encloses_abs (encloses_sub (entry_cover h sym i j)
    (binary64_laws.pt _))) (binary64_laws.pt _)

theorem stored_diag (a d : Array Interval) (i : Fin 15) :
    mat 15 15 (stored a d) i i = realOf d[i.val]!.hi := by
  obtain ⟨h, r, c, _⟩ := range_index i i
  unfold mat stored
  rw [build_get h, r, c, ite_eq_left (beq_iff_eq.mpr rfl), to_index]

theorem stored_off (a d : Array Interval) (i j : Fin 15) (ne : i ≠ j) :
    mat 15 15 (stored a d) i j = mid a i j := by
  obtain ⟨h, r, c, _⟩ := range_index i j
  have hn : ¬ (ix i == ix j) = true := by
    rw [beq_iff_eq]
    intro he
    have := congrArg UInt64.toNat he
    rw [to_index, to_index] at this
    exact ne (Fin.ext this)
  unfold mat stored
  rw [build_get h, r, c, ite_eq_right hn]
  rfl

theorem row_dominates {a : Array Interval} {P : Covariance} {s : Array Float}
    (h : Covers a P) (sym : Pᵀ = P) (pos : ∀ i : Fin 15, 0 < realOf s[i.val]!)
    (ok : all (diagonal a s) 15 = true) :
    (mat 15 15 (stored a (diagonal a s)) - P).PosSemidef := by
  let f (i : Fin 15) := realOf s[i.val]!
  let E : Covariance := fun i j => |P i j - mid a i j| / f j / f i
  refine RowBound.sub_posSemidef (E := E) sym (mid_symmetric a) pos ?_ (stored_off a (diagonal a s)) ?_
  · intro i j
    have hi : f i ≠ 0 := (pos i).ne'
    have hj : f j ≠ 0 := (pos j).ne'
    change _ ≤ f i * f j * E i j
    exact le_of_eq (by unfold E; field_simp)
  · intro i
    rw [stored_diag]
    have hi : f i ≠ 0 := (pos i).ne'
    have eq : f i ^ 2 * ∑ j, E i j =
        f i * ∑ j, |P i j - mid a i j| / f j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold E; field_simp
    change mid a i i + f i ^ 2 * ∑ j, E i j ≤ _
    rw [eq]
    exact (diagonal_cover h sym s i (all_ok ok i.isLt)).2.2.2.2

theorem relative_cover {a : Array Interval} {P : Covariance} (h : Covers a P)
    (sym : Pᵀ = P) (d : Array Interval) (i : Fin 15) :
    let v := mat 15 15 (stored a d) i i
    Encloses (relative a d)[i.val]! ((v - P i i) / v) := by
  simp only [stored_diag]
  unfold relative
  rw [build_get (show i.val < (15 : UInt64).toNat from i.isLt), to_index]
  exact encloses_div (encloses_sub (binary64_laws.pt _) (entry_cover h sym i i))
    (binary64_laws.pt _)

def Bounded (b : Array Float) (P : Covariance) (limit : Float) : Prop :=
  let B := mat 15 15 b
  Values b 225 ∧ B.PosDef ∧ (B - P).PosSemidef ∧
    ∀ i, (B i i - P i i) / B i i ≤ realOf limit

theorem retain_sound {a : Array Interval} {s : Array Float} {P : Covariance} {limit : Float}
    (h : Covers a P) (sym : Pᵀ = P) (fit : s.size < 2^64)
    (args : parameters s limit = true) (ok : (retain a s limit).1 = 0) :
    Bounded (retain a s limit).2 P limit := by
  obtain ⟨pos, fin, _⟩ := parameters_ok fit args
  simp only [retain] at ok ⊢
  split_ifs at ok ⊢
  · rename_i hd hr hw hp
    simp only [Bounded]
    have sz : (stored a (diagonal a s)).size = 225 := by simp [stored, build_size]
    obtain ⟨_, _, _, ff, _, pd⟩ := positive_sound (by rw [sz]; decide) hp
    rw [sz] at ff
    refine ⟨?_, pd, row_dominates h sym pos hd, fun i => ?_⟩
    · exact ⟨sz, ff⟩
    · exact upper hr hw fin i.isLt (relative_cover h sym (diagonal a s) i)
  all_goals simp [fail] at ok

theorem covariance_sound {lo hi s : Array Float} {limit : Float} {P : Covariance}
    (fit : s.size < 2^64) (ok : (covariance lo hi s limit).1 = 0)
    (sym : Pᵀ = P) (hl : ∀ i j, mat 15 15 lo i j ≤ P i j)
    (hh : ∀ i j, P i j ≤ mat 15 15 hi i j) :
    Bounded (covariance lo hi s limit).2 P limit := by
  unfold covariance at ok ⊢
  split_ifs at ok ⊢
  · rename_i h _
    refine retain_sound ?_ sym fit (Bool.and_eq_true_iff.mp h).2 ok
    exact fun i j => endpoints_cover (range_index i j).1 (hl i j) (hh i j)
  all_goals simp [fail] at ok

theorem transport_sound {t p s : Array Float} {limit : Float}
    (fp : p.size < 2^64) (fs : s.size < 2^64) (ok : (transport t p s limit).1 = 0) :
    let T := mat 15 15 t
    let P := mat 15 15 p
    P.PosDef ∧ Bounded (transport t p s limit).2 (T * P * Tᵀ) limit := by
  simp only [transport] at ok ⊢
  split at ok
  next h =>
    rw [ite_eq_left h]
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_, _, _, _, sym, pd⟩ := positive_sound fp (Bool.and_eq_true_iff.mp a).2
    change (mat 15 15 p)ᵀ = mat 15 15 p at sym
    refine ⟨pd, retain_sound (transform_cover t p sym) ?_ fs b ok⟩
    rw [transpose_mul, transpose_mul, transpose_transpose, sym, Matrix.mul_assoc]
  next => simp [fail] at ok

theorem propagated_bound {T B P Q : Covariance} (h : (B - T * P * Tᵀ).PosSemidef)
    (p : (P - Q).PosSemidef) : (B - T * Q * Tᵀ).PosSemidef := by
  have d := p.mul_mul_conjTranspose_same T
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at d
  simpa using h.add d

abbrev scaleIndex (i : ℕ) : ℕ := if i < 15 then i else i - 12

def Accurate (b lo hi s : Array Float) (limit : Float) : Prop :=
  Values b 18 ∧ ∀ i < 18, 0 < realOf s[scaleIndex i]! ∧
    ∀ x : ℝ, realOf lo[i]! ≤ x → x ≤ realOf hi[i]! →
      |x - realOf b[i]!| / realOf s[scaleIndex i]! ≤ realOf limit

theorem spread_get (a : Array Interval) (s : Array Float) (i : ℕ) (hi : i < 18) :
    (spread a s)[i]! =
      div (Library.Numerics.Interval.abs (sub a[i]! (point (center a[i]!))))
        (point s[scaleIndex i]!) := by
  have idx : ∀ j : Fin 18, (ix j).toNat = j.val ∧
      (if ix j < 15 then ix j else ix j - 12).toNat = scaleIndex j.val := by decide +kernel
  obtain ⟨r, k⟩ := idx ⟨i,hi⟩
  unfold spread
  rw [build_get (show i < (18 : UInt64).toNat from hi)]
  change i.toUInt64.toNat = i at r
  change (if i.toUInt64 < 15 then i.toUInt64 else i.toUInt64 - 12).toNat = scaleIndex i at k
  simp only
  rw [r, k]

theorem centers_accurate {lo hi s : Array Float} {limit : Float}
    (fin : Finite limit.toBits) (pos : ∀ i : Fin 15, 0 < realOf s[i.val]!)
    (ok : all (spread (endpoints lo hi 18) s) 18 = true)
    (hw : within (spread (endpoints lo hi 18) s) 18 limit = true) :
    Accurate (LeanExe.build 18 fun i => center (endpoints lo hi 18)[i.toNat]!) lo hi s limit := by
  constructor
  · refine ⟨by simp [build_size], fun i h => ?_⟩
    have hi : i < (18 : UInt64).toNat := h
    rw [build_get hi, UInt64.toNat_ofNat_of_lt' (hi.trans (18 : UInt64).toNat_lt_size)]
    have st := all_ok ok hi
    rw [spread_get _ _ i h] at st
    exact (point_sound (sub_sound (abs_sound (div_sound st).1).1).2.1).1
  · intro i h
    have hidx : scaleIndex i < 15 := by unfold scaleIndex; split <;> omega
    refine ⟨pos ⟨_, hidx⟩, fun x l u => ?_⟩
    have hi : i < (18 : UInt64).toNat := h
    rw [build_get hi, UInt64.toNat_ofNat_of_lt' (hi.trans (18 : UInt64).toNat_lt_size)]
    apply upper ok hw fin hi
    rw [spread_get _ _ i h]
    exact encloses_div (encloses_abs (encloses_sub (endpoints_cover hi l u)
      (binary64_laws.pt _))) (binary64_laws.pt _)

theorem correction_sound {lo hi s : Array Float} {limit : Float}
    (fit : s.size < 2^64) (ok : (correction lo hi s limit).1 = 0) :
    Accurate (correction lo hi s limit).2 lo hi s limit := by
  simp only [correction] at ok ⊢
  split_ifs at ok ⊢
  · rename_i args hr hw
    obtain ⟨pos, fin, _⟩ := parameters_ok fit (Bool.and_eq_true_iff.mp args).2
    simp only
    exact centers_accurate fin pos hr hw
  all_goals simp [fail] at ok

end Imu.Storage
