module

public import Imu.FusionCompiled
public import Imu.FusionProof
public import Imu.StorageMaster
public import Imu.Bounds

@[expose] public section
namespace Imu.Fusion
open Observation Matrix

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2500000

theorem velocity_cost (v : Arguments) : compiled.velocity.bound v ≤ 57280 := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := v
  have cost := Imu.velocity_bound (a, b, c, d, e, f, g, h, i)
  simp only [compiled.velocity.bound_eq, Imu.compiled.velocity.bound_eq,
    compiled.positive.bound_eq, Imu.compiled.positive.bound_eq,
    compiled.points.bound_eq, Imu.compiled.points.bound_eq,
    compiled.correct.bound_eq, Imu.compiled.correct.bound_eq,
    compiled.withhold.bound_eq, Imu.compiled.withhold.bound_eq,
    compiled.spin.bound_eq, Imu.compiled.spin.bound_eq,
    compiled.residual.bound_eq, Imu.compiled.residual.bound_eq,
    compiled.jacobian.bound_eq, Imu.compiled.jacobian.bound_eq,
    compiled.crossCov.bound_eq, Imu.compiled.crossCov.bound_eq,
    compiled.innovationCov.bound_eq, Imu.compiled.innovationCov.bound_eq,
    compiled.finish.bound_eq, Imu.compiled.finish.bound_eq,
    compiled.release.bound_eq, Imu.compiled.release.bound_eq,
    compiled.extract.bound_eq, Imu.compiled.extract.bound_eq,
    compiled.solve.bound_eq, Imu.compiled.solve.bound_eq,
    compiled.reduceBlock.bound_eq, Imu.compiled.reduceBlock.bound_eq,
    compiled.elimStep.bound_eq, Imu.compiled.elimStep.bound_eq] at cost ⊢
  exact cost

theorem inject_cost (v : Motion.Injection) : compiled.inject.bound v ≤ 4096 := by
  obtain ⟨a, b⟩ := v
  have cost := Motion.inject_bound (a, b)
  simp only [compiled.inject.bound_eq, Motion.compiled.inject.bound_eq,
    compiled.resetMatrix.bound_eq, Motion.compiled.resetMatrix.bound_eq,
    compiled.candidate.bound_eq, Motion.compiled.candidate.bound_eq,
    compiled.failed.bound_eq, Motion.compiled.failed.bound_eq] at cost ⊢
  exact cost

theorem predict_cost (v : Motion.Prediction) : compiled.predict.bound v ≤ 8192 := by
  obtain ⟨a, b, c, d⟩ := v
  have cost := Motion.predict_bound (a, b, c, d)
  simp only [compiled.predict.bound_eq, Motion.compiled.predict.bound_eq,
    compiled.candidate.bound_eq, Motion.compiled.candidate.bound_eq,
    compiled.failed.bound_eq, Motion.compiled.failed.bound_eq,
    compiled.matrix.bound_eq, Motion.compiled.matrix.bound_eq,
    compiled.move.bound_eq, Motion.compiled.move.bound_eq,
    compiled.differential.bound_eq, Motion.compiled.differential.bound_eq,
    compiled.transition.bound_eq, Motion.compiled.transition.bound_eq] at cost ⊢
  exact cost

theorem rotation_cost (x : Array Float) : compiled.rotation.bound x ≤ 1024 := by
  have cost := Motion.rotation_bound x
  simp only [compiled.rotation.bound_eq, Motion.compiled.rotation.bound_eq,
    compiled.matrix.bound_eq, Motion.compiled.matrix.bound_eq] at cost ⊢
  exact cost

theorem correction_cost (v : Storage.Args) : compiled.correction.bound v ≤ 1536 := by
  obtain ⟨a, b, c, d⟩ := v
  have cost := Storage.correction_bound (a, b, c, d)
  simp only [compiled.correction.bound_eq, Storage.compiled.correction.bound_eq,
    compiled.endpoints.bound_eq, Storage.compiled.endpoints.bound_eq,
    compiled.spread.bound_eq, Storage.compiled.spread.bound_eq,
    compiled.fail.bound_eq, Storage.compiled.fail.bound_eq] at cost ⊢
  exact cost

theorem covariance_cost (v : Storage.Args) : compiled.covariance.bound v ≤ 16384 := by
  obtain ⟨a, b, c, d⟩ := v
  have cost := Storage.covariance_bound (a, b, c, d)
  simp only [compiled.covariance.bound_eq, Storage.compiled.covariance.bound_eq,
    compiled.endpoints.bound_eq, Storage.compiled.endpoints.bound_eq,
    compiled.retain.bound_eq, Storage.compiled.retain.bound_eq,
    compiled.diagonal.bound_eq, Storage.compiled.diagonal.bound_eq,
    compiled.relative.bound_eq, Storage.compiled.relative.bound_eq,
    compiled.stored.bound_eq, Storage.compiled.stored.bound_eq,
    compiled.positive.bound_eq, Storage.compiled.positive.bound_eq,
    compiled.points.bound_eq, Storage.compiled.points.bound_eq,
    compiled.fail.bound_eq, Storage.compiled.fail.bound_eq] at cost ⊢
  exact cost

theorem transport_cost (v : Storage.Args) : compiled.transport.bound v ≤ 36864 := by
  obtain ⟨a, b, c, d⟩ := v
  have cost := Storage.transport_bound (a, b, c, d)
  simp only [compiled.transport.bound_eq, Storage.compiled.transport.bound_eq,
    compiled.transform.bound_eq, Storage.compiled.transform.bound_eq,
    compiled.dotRows.bound_eq, Storage.compiled.dotRows.bound_eq,
    compiled.retain.bound_eq, Storage.compiled.retain.bound_eq,
    compiled.diagonal.bound_eq, Storage.compiled.diagonal.bound_eq,
    compiled.relative.bound_eq, Storage.compiled.relative.bound_eq,
    compiled.stored.bound_eq, Storage.compiled.stored.bound_eq,
    compiled.positive.bound_eq, Storage.compiled.positive.bound_eq,
    compiled.points.bound_eq, Storage.compiled.points.bound_eq,
    compiled.fail.bound_eq, Storage.compiled.fail.bound_eq] at cost ⊢
  exact cost

theorem ready_cost (v : Array Float × Array Float) : compiled.ready.bound v ≤ 5456 := by
  obtain ⟨x,p⟩ := v
  rw [compiled.ready.bound_eq]
  rw [compiled.positive.bound_eq, compiled.points.bound_eq]
  split_ifs <;> decide +kernel

def Sized (x p : Array Float) : Prop := x.size ≤ 16 ∧ p.size ≤ 225

theorem copy_cost (x p : Array Float) (h : Sized x p) :
    compiled.copy.bound x + compiled.copy.bound p ≤ 2048 := by
  obtain ⟨a,b⟩ := h
  rw [compiled.copy.bound_eq, compiled.copy.bound_eq, Nat.toUInt64_eq, Nat.toUInt64_eq,
    UInt64.toNat_ofNat_of_lt' (show x.size < 2^64 by omega),
    UInt64.toNat_ofNat_of_lt' (show p.size < 2^64 by omega),
    Verified.blockCost_eq, Verified.blockCost_eq]
  omega

abbrev PropagateArgs := Array Float × Array Float × Array Float × Array Float × Float × Float
abbrev ObserveArgs := Array Float × Array Float × Array Float × Array Float ×
  Array Float × Array Float × Float × Float

theorem propagate_cost (v : PropagateArgs) (h : Sized v.1 v.2.1) :
    compiled.propagate.bound v ≤ 48000 := by
  obtain ⟨x,p,a,b,dt,l⟩ := v
  have hk := copy_cost x p h
  have hm := predict_cost (x,a,b,dt)
  have ht := transport_cost ((Motion.predict x a b dt).2.2, p, scales p, l)
  rw [compiled.propagate.bound_eq]
  simp only [compiled.scales.bound_eq, compiled.keep.bound_eq, Verified.blockCost_eq,
    UInt64.reduceToNat]
  split_ifs <;> omega

theorem replace_cost (x p s c b : Array Float) (lo hi l : Float) (h : Sized x p) :
    compiled.replace.bound (x,p,s,c,b,lo,hi,l) ≤ 43008 := by
  have hk := copy_cost x p h
  have hm := inject_cost (x,c)
  have ht := transport_cost ((Motion.inject x c).2.2,b,s,l)
  rw [compiled.replace.bound_eq]
  simp only [compiled.keep.bound_eq]
  split_ifs <;> omega

theorem apply_cost (x p : Array Float) (a : Result) (l : Float) (h : Sized x p) :
    compiled.applyEstimate.bound (x,p,a,l) ≤ 65536 := by
  have hk := copy_cost x p h
  have hc := correction_cost (part a.lower 0 18, part a.upper 0 18, scales p, l)
  have hb := covariance_cost (part a.lower 18 225, part a.upper 18 225, scales p, l)
  have hr := replace_cost x p (scales p)
    (Storage.correction (part a.lower 0 18) (part a.upper 0 18) (scales p) l).2
    (Storage.covariance (part a.lower 18 225) (part a.upper 18 225) (scales p) l).2 a.lo a.hi l h
  rw [compiled.applyEstimate.bound_eq]
  simp only [compiled.part.bound_eq, compiled.scales.bound_eq, compiled.keep.bound_eq,
    Verified.blockCost_eq, UInt64.reduceToNat]
  split_ifs <;> omega

theorem observe_cost (v : ObserveArgs) (h : Sized v.1 v.2.1) :
    compiled.observe.bound v ≤ 124000 := by
  obtain ⟨x,p,g,r,z,n,t,l⟩ := v
  have hk := copy_cost x p h
  have hr := rotation_cost x
  have hv := velocity_cost (part x 3 3, Motion.rotation x, g, part x 10 3, r, z, p, n, t)
  let a := velocity (part x 3 3) (Motion.rotation x) g (part x 10 3) r z p n t
  have ha := apply_cost x p ⟨a.status, a.verdict, a.lo, a.hi, a.lower, a.upper⟩ l h
  dsimp only [a] at ha
  rw [compiled.observe.bound_eq]
  simp only [compiled.part.bound_eq, compiled.keep.bound_eq, Verified.blockCost_eq,
    UInt64.reduceToNat]
  split_ifs <;> omega

theorem fusion_ready : Verified.Ready compiled.module compiled.tables
    (Verified.initialHeap compiled.tables) compiled.module.initialStore :=
  Verified.Ready.initial rfl compiled.initial

theorem ready_master :
    Verified.Master compiled.module compiled.tables "ready" (fun _ : Array Float × Array Float => 5456)
      (fun ⟨x,p⟩ => Sized x p) (fun ⟨x,p⟩ (ok : Bool) =>
        ok = ready x p ∧ (ok = true → Motion.stateOK x = true ∧ (mat 15 15 p).PosDef)) := by
  refine .of_trapFree (.ofA compiled.ready.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (ready_cost x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (ready_cost x) _)) ?_
  rintro _ _ _ ⟨x,p⟩ _ ⟨_,hp⟩
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨hx,hp'⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hx, (positive_sound (show p.size < 2^64 by omega) hp').2.2.2.2.2⟩

def PropagationSpec (v : PropagateArgs) (out : Change) : Prop :=
  let (x,p,a,b,t,l) := v
  out = propagate x p a b t l ∧ Preserves out x p ∧
    (out.stage = 0 → Advanced out x p a b t l)

def ObservationSpec (v : ObserveArgs) (out : Change) : Prop :=
  let (x,p,g,r,z,n,t,l) := v
  out = observe x p g r z n t l ∧ Preserves out x p ∧
    (out.stage = 0 → Observed out x p g r z n t l)

theorem PropagationSpec.next {x p a b : Array Float} {t l : Float} {out : Change}
    (step : PropagationSpec (x,p,a,b,t,l) out) (start : Valid x p) :
    Valid out.state out.prior := by
  by_cases ok : out.stage = 0
  · exact (step.2.2 ok).2.2.1
  · obtain ⟨hx, hp⟩ := step.2.1 ok
    rwa [hx, hp]

theorem ObservationSpec.next {x p g r z n : Array Float} {t l : Float} {out : Change}
    (step : ObservationSpec (x,p,g,r,z,n,t,l) out) (start : Valid x p) :
    Valid out.state out.prior := by
  by_cases ok : out.stage = 0
  · obtain ⟨_, _, _, _, _, _, reset⟩ := (step.2.2 ok).2.2.2.2
    exact reset.2.2.1
  · obtain ⟨hx, hp⟩ := step.2.1 ok
    rwa [hx, hp]

def ObservationDomain (v : ObserveArgs) : Prop :=
  let (x,p,g,r,z,n,_,_) := v
  Sized x p ∧ g.size ≤ 3 ∧ r.size ≤ 3 ∧ z.size ≤ 3 ∧ n.size ≤ 9

theorem propagate_master :
    Verified.Master compiled.module compiled.tables "propagate" compiled.propagate.bound
      (fun v : PropagateArgs => Sized v.1 v.2.1) PropagationSpec := by
  refine .of_trapFree (.ofA compiled.propagate.trapFree) nofun (by decide +kernel)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rintro _ _ _ ⟨x,p,a,b,t,l⟩ _ ⟨hx,hp⟩
  have sx : x.size < 2^64 := by change x.size ≤ 16 at hx; omega
  have sp : p.size < 2^64 := by change p.size ≤ 225 at hp; omega
  exact ⟨rfl, propagate_preserves sx sp a b t l, propagate_sound sp x a b t l⟩

theorem observe_master :
    Verified.Master compiled.module compiled.tables "observe" compiled.observe.bound
      ObservationDomain ObservationSpec := by
  refine .of_trapFree (.ofA compiled.observe.trapFree) nofun (by decide +kernel)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rintro _ _ _ ⟨x,p,g,r,z,n,t,l⟩ _ h
  dsimp only [ObservationDomain, Sized] at h
  have hx : x.size < 2^64 := by omega
  have fit : Inputs p g r z n := by unfold Inputs; omega
  exact ⟨rfl, observe_preserves hx fit.1 g r z n t l, observe_sound fit x t l⟩

#print axioms ready_master
#print axioms propagate_master
#print axioms observe_master
end Imu.Fusion
