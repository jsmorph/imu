module

public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-! The GNSS eligibility rule for one scheduled epoch.

The model follows `assignPacket` and `observation` of the host's `schedule.mjs`, with `pairIssue`
of `replay.mjs`, for one scheduled key `(receiver, boot, week, time of week)`, its measurement time
`t` under one frozen clock mapping, a delay `L`, and `recordedThrough`.  Times are natural numbers,
and the deadline `t + L` is inclusive.  `observation` folds the records in recording order and
returns `pending`, `withheld`, or `eligible` with the stored PVT and COV records.

The theorems characterize the result by counts of occurrences in the record list:
`observation_pending_iff`, `observation_eligible_iff`, and `observation_withheld_iff`.  An
eligible result needs `recordedThrough ≥ t + L`, no record of the key before `t`, exactly one PVT
and exactly one COV of the key in `[t, t + L]`, counted with multiplicity, both valid, and it
returns those records.  `observation_agree` makes the result depend only on the records that
arrive by the deadline and on whether the epoch is closed, `observation_append_late` and
`observation_extend` keep it when later arrivals are appended, `observation_key` discards records of
other keys, and `supply_unique` shows that a returned record belongs to one key.

The model assumes valid metadata, decoded frames whose message type is PVT or COV, and a validity
flag on each.  It filters records by key, while the host filters by receiver, boot, and the
measurement time computed from week and time of week; the two filters agree when the decoded time
of week is below one week, which the decoder must ensure.  The rule concerns exact integers and
one epoch.  It is a reference for the host's decision and says nothing about JavaScript, decoding,
a clock mapping that changes, the data structures shared between epochs, or the safety of an
aircraft. -/

namespace Imu.Deadline

/-- The two decoded messages of an observation, UBX-NAV-PVT and UBX-NAV-COV. -/
inductive Kind where
  | pvt
  | cov
  deriving DecidableEq, Repr

/-- The scheduled key: receiver, boot, GPS week, and time of week in milliseconds. -/
structure Key where
  receiver : String
  boot : Nat
  week : Nat
  tow : Nat
  deriving DecidableEq, Repr

/-- A decoded record in recording order: its key, arrival time, kind, validity flag, and decoded
content, which can carry the packet's index to identify the record. -/
structure Record (α : Type) where
  key : Key
  arrival : Nat
  kind : Kind
  valid : Bool
  data : α
  deriving DecidableEq, Repr

/-- One scheduled epoch: key, measurement time `t` from the frozen clock mapping, delay `L`, and
`recordedThrough`. -/
structure Epoch where
  key : Key
  t : Nat
  delay : Nat
  through : Nat
  deriving DecidableEq, Repr

/-- The pair state of `schedule.mjs` for one epoch. -/
structure Acc (α : Type) where
  early : Bool
  duplicate : Bool
  pvt : Option (Record α)
  cov : Option (Record α)
  deriving DecidableEq, Repr

variable {α : Type}

def start : Acc α := ⟨false, false, none, none⟩

def store (acc : Acc α) (r : Record α) : Acc α :=
  match r.kind with
  | .pvt => if acc.pvt.isSome then { acc with duplicate := true } else { acc with pvt := some r }
  | .cov => if acc.cov.isSome then { acc with duplicate := true } else { acc with cov := some r }

/-- `assignPacket` of `schedule.mjs` restricted to one epoch, for valid metadata and decoded
frames: records after the recording, of other keys, or after `t + L` are ignored, nothing is
stored before closure, a record before `t` marks the epoch, and a second record of a kind in the
window marks a duplicate. -/
def assign (e : Epoch) (acc : Acc α) (r : Record α) : Acc α :=
  if e.through < r.arrival then acc
  else if r.key ≠ e.key then acc
  else if e.t + e.delay < r.arrival then acc
  else if e.through < e.t + e.delay then acc
  else if r.arrival < e.t then { acc with early := true }
  else store acc r

/-- `pairIssue` of `replay.mjs`, with its checks of the delays. -/
def pairIssue (e : Epoch) (acc : Acc α) : Bool :=
  acc.duplicate ||
    match acc.pvt, acc.cov with
    | some p, some c =>
      decide (p.arrival < e.t) || decide (c.arrival < e.t) ||
        decide (e.t + e.delay < max p.arrival c.arrival) || !p.valid || !c.valid
    | _, _ => true

inductive Decision (α : Type) where
  | eligible (pvt cov : Record α)
  | pending
  | withheld
  deriving DecidableEq, Repr

/-- `observation` of `schedule.mjs` for one scheduled epoch. -/
def observation (e : Epoch) (rs : List (Record α)) : Decision α :=
  if e.through < e.t + e.delay then .pending
  else
    let acc := rs.foldl (assign e) start
    if acc.early || pairIssue e acc then .withheld
    else match acc.pvt, acc.cov with
      | some p, some c => .eligible p c
      | _, _ => .withheld

/-- A record of the key before the measurement time. -/
def early (e : Epoch) (r : Record α) : Bool := decide (r.key = e.key ∧ r.arrival < e.t)

/-- A record of the key and kind in the inclusive window `[t, t + L]`. -/
def windowed (e : Epoch) (k : Kind) (r : Record α) : Bool :=
  decide (r.key = e.key ∧ e.t ≤ r.arrival ∧ r.arrival ≤ e.t + e.delay ∧ r.kind = k)

/-- The list specification of eligibility, by counts of occurrences. -/
def Eligible (e : Epoch) (rs : List (Record α)) (p c : Record α) : Prop :=
  e.t + e.delay ≤ e.through ∧ rs.countP (early e) = 0 ∧
    rs.countP (windowed e .pvt) = 1 ∧ p ∈ rs ∧ windowed e .pvt p ∧
    rs.countP (windowed e .cov) = 1 ∧ c ∈ rs ∧ windowed e .cov c ∧
    p.valid ∧ c.valid

theorem assign_closed {e : Epoch} (h : e.t + e.delay ≤ e.through) (acc : Acc α) (r : Record α) :
    assign e acc r =
      if early e r then { acc with early := true }
      else if windowed e .pvt r || windowed e .cov r then store acc r else acc := by
  unfold assign early windowed
  have hc : ¬ e.through < e.t + e.delay := by omega
  by_cases hk : r.key = e.key <;> by_cases h1 : r.arrival < e.t <;>
    by_cases h2 : r.arrival ≤ e.t + e.delay <;> by_cases h3 : e.through < r.arrival <;>
    cases r.kind <;> simp [hk, h1, h2, h3, hc] <;> (try split_ifs) <;> (first | rfl | omega)


def dupFrom (o : Option (Record α)) (n : Nat) : Bool :=
  if o.isSome then decide (1 ≤ n) else decide (2 ≤ n)

/-- The state after a fold from `acc` over a closed epoch. -/
def summary (e : Epoch) (acc : Acc α) (rs : List (Record α)) : Acc α :=
  ⟨acc.early || rs.any (early e),
    acc.duplicate || dupFrom acc.pvt (rs.countP (windowed e .pvt)) ||
      dupFrom acc.cov (rs.countP (windowed e .cov)),
    acc.pvt.or (rs.filter (windowed e .pvt)).head?,
    acc.cov.or (rs.filter (windowed e .cov)).head?⟩

theorem early_not_windowed {e : Epoch} {r : Record α} (h : early e r = true) (k : Kind) :
    windowed e k r = false := by
  simp only [early, windowed, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

theorem windowed_kind {e : Epoch} {r : Record α} {k : Kind} (h : windowed e k r = true) :
    r.kind = k := by
  simp only [windowed, decide_eq_true_eq] at h
  exact h.2.2.2

theorem windowed_other {e : Epoch} {r : Record α} (h : windowed e .pvt r = true) :
    windowed e .cov r = false := by
  simp only [windowed, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  intro h'
  rw [h.2.2.2] at h'
  exact absurd h'.2.2.2 (by decide)

theorem fold_closed {e : Epoch} (h : e.t + e.delay ≤ e.through) :
    ∀ (rs : List (Record α)) (acc : Acc α), rs.foldl (assign e) acc = summary e acc rs
  | [], acc => by
    cases acc with
    | mk a b p c => cases p <;> cases c <;> simp [summary, dupFrom]
  | r :: rs, acc => by
    rw [List.foldl_cons, fold_closed h rs, assign_closed h]
    by_cases he : early e r = true
    · simp [summary, he, early_not_windowed he]
    · by_cases hp : windowed e .pvt r = true
      · have hk := windowed_kind hp
        have hq := windowed_other hp
        cases hacc : acc.pvt <;>
          simp [he, hp, hq, store, hk, hacc, summary, dupFrom]
      · by_cases hq : windowed e .cov r = true
        · have hk := windowed_kind hq
          cases hacc : acc.cov <;>
            simp [he, hp, hq, store, hk, hacc, summary, dupFrom]
        · simp at he hp hq
          simp [he, hp, hq, summary]

/-- The list form of the decision of a closed epoch. -/
def decided (e : Epoch) (rs : List (Record α)) : Decision α :=
  match rs.filter (early e), rs.filter (windowed e .pvt), rs.filter (windowed e .cov) with
  | [], [p], [c] => if p.valid && c.valid then .eligible p c else .withheld
  | _, _, _ => .withheld

theorem any_eq_isEmpty (P : Record α → Bool) (rs : List (Record α)) :
    rs.any P = !(rs.filter P).isEmpty := by
  induction rs with
  | nil => rfl
  | cons r rs ih => by_cases h : P r <;> simp [h, ih]

theorem windowed_of_mem {e : Epoch} {k : Kind} {rs : List (Record α)} {p : Record α}
    (h : p ∈ rs.filter (windowed e k)) :
    e.t ≤ p.arrival ∧ p.arrival ≤ e.t + e.delay := by
  have := (List.mem_filter.1 h).2
  simp only [windowed, decide_eq_true_eq] at this
  exact ⟨this.2.1, this.2.2.1⟩

/-- After closure the one-pass fold computes `decided`. -/
theorem observation_closed {e : Epoch} (h : e.t + e.delay ≤ e.through) (rs : List (Record α)) :
    observation e rs = decided e rs := by
  have hc : ¬ e.through < e.t + e.delay := by omega
  unfold observation decided
  rw [ite_eq_right hc, fold_closed h]
  simp only [summary, start, Bool.false_or, dupFrom, Option.isSome_none, Option.none_or,
    List.countP_eq_length_filter, any_eq_isEmpty]
  generalize hE : rs.filter (early e) = E
  generalize hP : rs.filter (windowed e .pvt) = P
  generalize hC : rs.filter (windowed e .cov) = C
  have mP : ∀ p ∈ P, e.t ≤ p.arrival ∧ p.arrival ≤ e.t + e.delay := fun p hp =>
    windowed_of_mem (hP ▸ hp)
  have mC : ∀ p ∈ C, e.t ≤ p.arrival ∧ p.arrival ≤ e.t + e.delay := fun p hp =>
    windowed_of_mem (hC ▸ hp)
  rcases E with _ | ⟨x, E⟩
  · rcases P with _ | ⟨p, _ | ⟨p', P⟩⟩ <;> rcases C with _ | ⟨c, _ | ⟨c', C⟩⟩ <;>
      simp [pairIssue]
    have := mP p (by simp)
    have := mC c (by simp)
    cases p.valid <;> cases c.valid <;> simp
    omega
  · simp

/-- The decision is pending exactly when `recordedThrough < t + L`. -/
theorem observation_pending_iff (e : Epoch) (rs : List (Record α)) :
    observation e rs = .pending ↔ e.through < e.t + e.delay := by
  by_cases hc : e.through < e.t + e.delay
  · simp [observation, hc]
  · rw [observation_closed (by omega), iff_false_intro hc]
    unfold decided
    split <;> (try split) <;> simp

theorem filter_eq_nil (P : Record α → Bool) (rs : List (Record α)) :
    rs.filter P = [] ↔ rs.countP P = 0 := by
  rw [List.countP_eq_length_filter, List.length_eq_zero_iff]

theorem filter_eq_singleton (P : Record α → Bool) (rs : List (Record α)) (x : Record α) :
    rs.filter P = [x] ↔ rs.countP P = 1 ∧ x ∈ rs ∧ P x = true := by
  rw [List.countP_eq_length_filter]
  constructor
  · intro h
    have hx : x ∈ rs.filter P := by rw [h]; simp
    exact ⟨by rw [h]; rfl, (List.mem_filter.1 hx).1, (List.mem_filter.1 hx).2⟩
  · rintro ⟨hn, hx, hp⟩
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hn
    have : x ∈ rs.filter P := List.mem_filter.2 ⟨hx, hp⟩
    rw [hy, List.mem_singleton] at this
    rw [hy, this]

theorem decided_eligible_iff (e : Epoch) (rs : List (Record α)) (p c : Record α) :
    decided e rs = .eligible p c ↔
      rs.filter (early e) = [] ∧ rs.filter (windowed e .pvt) = [p] ∧
        rs.filter (windowed e .cov) = [c] ∧ p.valid = true ∧ c.valid = true := by
  unfold decided
  split
  · rename_i p' c' hE hP hC
    rw [hE, hP, hC]
    simp only [List.cons.injEq, and_true, true_and]
    by_cases hv : (p'.valid && c'.valid) = true
    · rw [ite_eq_left hv]
      simp only [Bool.and_eq_true] at hv
      constructor
      · intro h; cases h; exact ⟨rfl, rfl, hv⟩
      · rintro ⟨rfl, rfl, -⟩; rfl
    · rw [ite_eq_right hv]
      simp only [Bool.and_eq_true, not_and] at hv
      constructor
      · intro h; cases h
      · rintro ⟨rfl, rfl, hp, hc⟩; exact absurd hc (hv hp)
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hE hP hC _ _
    exact h p c hE hP hC

/-- The characterization: an eligible decision returns the unique valid PVT and COV of the
window, with no matching record before `t`, once the recording reaches `t + L`. -/
theorem observation_eligible_iff (e : Epoch) (rs : List (Record α)) (p c : Record α) :
    observation e rs = .eligible p c ↔ Eligible e rs p c := by
  by_cases hc : e.through < e.t + e.delay
  · simp only [observation, hc, ite_true, reduceCtorEq, false_iff, Eligible, not_and]
    intro h; omega
  · rw [observation_closed (by omega), decided_eligible_iff, filter_eq_nil, filter_eq_singleton,
      filter_eq_singleton]
    simp only [Eligible]
    constructor
    · rintro ⟨h0, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩
      exact ⟨by omega, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · rintro ⟨-, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h0, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩

/-- The decision is withheld exactly when the epoch is closed and no pair meets `Eligible`. -/
theorem observation_withheld_iff (e : Epoch) (rs : List (Record α)) :
    observation e rs = .withheld ↔
      e.t + e.delay ≤ e.through ∧ ∀ p c, ¬ Eligible e rs p c := by
  constructor
  · intro h
    refine ⟨?_, fun p c hpc => ?_⟩
    · refine Nat.le_of_not_lt fun hc => ?_
      have := (observation_pending_iff e rs).2 hc
      rw [h] at this; cases this
    · rw [← observation_eligible_iff, h] at hpc; cases hpc
  · rintro ⟨hc, hn⟩
    cases hd : observation e rs with
    | eligible p c => exact absurd ((observation_eligible_iff e rs p c).1 hd) (hn p c)
    | pending => have := (observation_pending_iff e rs).1 hd; omega
    | withheld => rfl

theorem early_key {e : Epoch} {r : Record α} (h : early e r = true) : r.key = e.key := by
  simp only [early, decide_eq_true_eq] at h; exact h.1

theorem windowed_key {e : Epoch} {k : Kind} {r : Record α} (h : windowed e k r = true) :
    r.key = e.key := by
  simp only [windowed, decide_eq_true_eq] at h; exact h.1

/-- Dropping records that are neither early nor in the window leaves the decision unchanged. -/
theorem decided_filter {e : Epoch} (Q : Record α → Bool)
    (hQ : ∀ r, early e r = true ∨ windowed e .pvt r = true ∨ windowed e .cov r = true →
      Q r = true)
    (rs : List (Record α)) : decided e (rs.filter Q) = decided e rs := by
  have keep : ∀ P : Record α → Bool, (∀ r, P r = true → Q r = true) →
      (rs.filter Q).filter P = rs.filter P := fun P hP => by
    rw [List.filter_filter]
    congr 1
    funext r
    cases h : P r
    · rfl
    · simp [hP r h]
  unfold decided
  rw [keep _ fun r h => hQ r (.inl h), keep _ fun r h => hQ r (.inr (.inl h)),
    keep _ fun r h => hQ r (.inr (.inr h))]

theorem observation_filter {e : Epoch} (Q : Record α → Bool)
    (hQ : ∀ r, early e r = true ∨ windowed e .pvt r = true ∨ windowed e .cov r = true →
      Q r = true)
    (rs : List (Record α)) : observation e (rs.filter Q) = observation e rs := by
  by_cases hc : e.through < e.t + e.delay
  · simp [observation, hc]
  · rw [observation_closed (by omega), observation_closed (by omega), decided_filter Q hQ]

/-- Records of other keys have no effect. -/
theorem observation_key (e : Epoch) (rs : List (Record α)) :
    observation e (rs.filter fun r => decide (r.key = e.key)) = observation e rs :=
  observation_filter _ (fun r h => by
    rcases h with h | h | h
    · simp [early_key h]
    · simp [windowed_key h]
    · simp [windowed_key h]) rs

/-- Whether a record arrives by the inclusive deadline `t + L`. -/
def byDeadline (e : Epoch) (r : Record α) : Bool := decide (r.arrival ≤ e.t + e.delay)

theorem affects_byDeadline {e : Epoch} {r : Record α}
    (h : early e r = true ∨ windowed e .pvt r = true ∨ windowed e .cov r = true) :
    byDeadline e r = true := by
  simp only [byDeadline, decide_eq_true_eq]
  rcases h with h | h | h <;> simp only [early, windowed, decide_eq_true_eq] at h <;> omega

/-- Recordings whose records through the deadline agree, closed or open alike, give the same
decision. -/
theorem observation_agree {e : Epoch} {R : Nat} {rs rs' : List (Record α)}
    (hR : e.through < e.t + e.delay ↔ R < e.t + e.delay)
    (h : rs.filter (byDeadline e) = rs'.filter (byDeadline e)) :
    observation e rs = observation { e with through := R } rs' := by
  by_cases hc : e.through < e.t + e.delay
  · simp [observation, hc, hR.1 hc]
  · have hc' : ¬ R < e.t + e.delay := fun h' => hc (hR.2 h')
    rw [observation_closed (by omega), observation_closed (e := { e with through := R })
      (by simp only; omega), ← decided_filter (byDeadline e) (fun r => affects_byDeadline) rs, h,
      decided_filter (byDeadline e) (fun r => affects_byDeadline) rs']
    rfl

/-- Appending records that arrive after the deadline leaves the decision unchanged. -/
theorem observation_append_late (e : Epoch) (rs more : List (Record α))
    (h : ∀ r ∈ more, e.t + e.delay < r.arrival) :
    observation e (rs ++ more) = observation e rs := by
  have hm : more.filter (byDeadline e) = [] := List.filter_eq_nil_iff.2 fun r hr => by
    simp only [byDeadline, decide_eq_true_eq]; have := h r hr; omega
  exact observation_agree (R := e.through) Iff.rfl (by rw [List.filter_append, hm, List.append_nil])

/-- A closed decision survives a longer recording: records appended after the old
`recordedThrough`, with a later `recordedThrough`. -/
theorem observation_extend {e : Epoch} {R : Nat} (rs more : List (Record α))
    (hc : e.t + e.delay ≤ e.through) (hR : e.through ≤ R) (h : ∀ r ∈ more, e.through < r.arrival) :
    observation { e with through := R } (rs ++ more) = observation e rs := by
  have hm : more.filter (byDeadline e) = [] := List.filter_eq_nil_iff.2 fun r hr => by
    simp only [byDeadline, decide_eq_true_eq]; have := h r hr; omega
  exact (observation_agree (R := R) (by omega)
    (by rw [List.filter_append, hm, List.append_nil])).symm

/-- An eligible decision returns records of its own key, so no record supplies two distinct
keys. -/
theorem supply_unique {e₁ e₂ : Epoch} {rs₁ rs₂ : List (Record α)} {p₁ c₁ p₂ c₂ r : Record α}
    (h₁ : observation e₁ rs₁ = .eligible p₁ c₁) (h₂ : observation e₂ rs₂ = .eligible p₂ c₂)
    (r₁ : r = p₁ ∨ r = c₁) (r₂ : r = p₂ ∨ r = c₂) : e₁.key = e₂.key := by
  obtain ⟨-, -, -, -, hp₁, -, -, hc₁, -⟩ := (observation_eligible_iff e₁ rs₁ p₁ c₁).1 h₁
  obtain ⟨-, -, -, -, hp₂, -, -, hc₂, -⟩ := (observation_eligible_iff e₂ rs₂ p₂ c₂).1 h₂
  have k₁ : r.key = e₁.key := by
    rcases r₁ with rfl | rfl
    · exact windowed_key hp₁
    · exact windowed_key hc₁
  have k₂ : r.key = e₂.key := by
    rcases r₂ with rfl | rfl
    · exact windowed_key hp₂
    · exact windowed_key hc₂
  rw [← k₁, k₂]

section Examples

def k : Key := ⟨"A", 1, 2300, 345600000⟩

/-- `t = 1000`, `L = 250`, recorded through the deadline `1250`. -/
def e : Epoch := ⟨k, 1000, 250, 1250⟩

def rec (key : Key) (arrival : Nat) (kind : Kind) (valid : Bool) (n : Nat) : Record Nat :=
  ⟨key, arrival, kind, valid, n⟩

example : observation e [rec k 1000 .pvt true 0, rec k 1250 .cov true 1] =
    .eligible (rec k 1000 .pvt true 0) (rec k 1250 .cov true 1) := by decide

example : observation { e with through := 1249 } [rec k 1000 .pvt true 0, rec k 1250 .cov true 1] =
    .pending := by decide

example : observation e [rec k 1000 .pvt true 0, rec k 1251 .cov true 1] = .withheld := by decide

example : observation e [rec k 999 .pvt true 2, rec k 1000 .pvt true 0, rec k 1250 .cov true 1] =
    .withheld := by decide

example : observation e
    [rec k 1000 .pvt true 0, rec k 1250 .cov true 1, rec k 1100 .pvt false 2] = .withheld := by
  decide

example : observation e
    [rec k 1000 .pvt true 0, rec k 1250 .cov true 1, rec k 1251 .pvt true 0] =
    .eligible (rec k 1000 .pvt true 0) (rec k 1250 .cov true 1) := by decide

example : observation e
    [rec k 1000 .pvt true 0, rec k 1000 .pvt true 0, rec k 1250 .cov true 1] = .withheld := by
  decide

example : observation e
    [rec k 1000 .pvt true 0, rec k 1200 .cov false 4, rec k 1250 .cov true 1] = .withheld := by
  decide

example : observation e
    [rec k 1000 .pvt true 0, rec ⟨"B", 1, 2300, 345600000⟩ 1100 .pvt true 3, rec k 1250 .cov true 1] =
    .eligible (rec k 1000 .pvt true 0) (rec k 1250 .cov true 1) := by decide

end Examples

end Imu.Deadline
