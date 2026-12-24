module

public import Imu.MotionCompiled
public import Verified.BoundFacts
public import Verified.Master

@[expose] public section
namespace Imu.Motion

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000

abbrev Step := UInt64 × Array Float × Array Float
abbrev Prediction := Array Float × Array Float × Array Float × Float
abbrev Injection := Array Float × Array Float

def checked (out : Step) : Prop :=
  (out.1 = 0 ∧ stateOK out.2.1 = true ∧ sizedFinite out.2.2 225 = true) ∨
  ((out.1 = 1 ∨ out.1 = 2 ∨ out.1 = 3) ∧ out.2.1 = #[] ∧ out.2.2 = #[])

theorem candidate_checked (x a : Array Float) : checked (candidate x a) := by
  unfold candidate
  split
  · next h => exact Or.inl ⟨rfl, Bool.and_eq_true_iff.mp h⟩
  · exact Or.inr ⟨.inr (.inr rfl), rfl, rfl⟩

theorem predict_checked (x f g : Array Float) (dt : Float) :
    checked (predict x f g dt) := by
  simp only [predict]
  split_ifs
  · exact candidate_checked ..
  all_goals simp [checked, failed]

theorem inject_checked (x c : Array Float) : checked (inject x c) := by
  simp only [inject]
  split_ifs
  · exact candidate_checked ..
  all_goals simp [checked, failed]

theorem predict_bound (v : Prediction) : compiled.predict.bound v ≤ 8192 := by
  obtain ⟨x,f,g,t⟩ := v
  rw [compiled.predict.bound_eq]
  simp only [compiled.candidate.bound_eq, compiled.failed.bound_eq, compiled.matrix.bound_eq,
    compiled.differential.bound_eq, compiled.transition.bound_eq, compiled.move.bound_eq]
  split_ifs <;> decide +kernel

theorem inject_bound (v : Injection) : compiled.inject.bound v ≤ 4096 := by
  obtain ⟨x,c⟩ := v
  rw [compiled.inject.bound_eq]
  simp only [compiled.candidate.bound_eq, compiled.failed.bound_eq, compiled.resetMatrix.bound_eq]
  split_ifs <;> decide +kernel

theorem rotation_bound (x : Array Float) : compiled.rotation.bound x ≤ 1024 := by
  rw [compiled.rotation.bound_eq, compiled.matrix.bound_eq]
  split <;> decide +kernel

theorem motion_ready : Verified.Ready compiled.module compiled.tables
    (Verified.initialHeap compiled.tables) compiled.module.initialStore :=
  Verified.Ready.initial rfl compiled.initial

theorem predict_master :
    Verified.Master compiled.module compiled.tables "predict" (fun _ : Prediction => 8192)
      (fun _ => True) (fun ⟨x,f,g,t⟩ (out : Step) => out = predict x f g t ∧ checked out) :=
  .of_trapFree (.ofA compiled.predict.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (predict_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (predict_bound x) _))
    fun _ _ _ ⟨_,_,_,_⟩ _ _ => ⟨rfl, predict_checked ..⟩

theorem inject_master :
    Verified.Master compiled.module compiled.tables "inject" (fun _ : Injection => 4096)
      (fun _ => True) (fun ⟨x,c⟩ (out : Step) => out = inject x c ∧ checked out) :=
  .of_trapFree (.ofA compiled.inject.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (inject_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (inject_bound x) _))
    fun _ _ _ ⟨_,_⟩ _ _ => ⟨rfl, inject_checked ..⟩

theorem rotation_master :
    Verified.Master compiled.module compiled.tables "rotation" (fun _ : Array Float => 1024)
      (fun _ => True) (fun x (out : Array Float) =>
        out = rotation x ∧ out.size = if stateOK x then 9 else 0) :=
  .of_trapFree (.ofA compiled.rotation.trapFree) nofun (by decide +kernel)
    (fun x _ _ _ h => h.mono (rotation_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (rotation_bound x) _))
    fun _ _ _ x _ _ => ⟨rfl, by unfold rotation; split <;> rfl⟩

#print axioms predict_master
#print axioms inject_master
#print axioms rotation_master
end Imu.Motion
