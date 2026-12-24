module

public import Imu.Bounds
public import Imu.Posterior
public import Verified.Master

@[expose] public section

namespace Imu

set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000

theorem velocity_export :
    ({name := "velocity", funcIdx := 50} : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem velocity_ready :
    Verified.Ready compiled.module compiled.tables
      (Verified.initialHeap compiled.tables) compiled.module.initialStore :=
  Verified.Ready.initial rfl compiled.initial

/-- A call from a ready store with represented inputs and room for 57,280 more bytes
returns the result of `velocity` without a trap.  The host retains its input arrays. -/
theorem velocity_master :
    Verified.Master compiled.module compiled.tables "velocity" (fun _ : Arguments => 57280)
      (fun ⟨v,R,g,b,r,z,p,n,_⟩ => Fits v R g b r z p n)
      (fun ⟨v,R,g,b,r,z,p,n,t⟩ (out : Result) =>
        out = velocity v R g b r z p n t ∧ out.spec v R g b r z p n t ∧
        (out.status = 0 → (posterior R g b r p n).PosDef)) :=
  .of_trapFree (.ofA compiled.velocity.trapFree) nofun velocity_export
    (fun x _ _ _ h => h.mono (velocity_bound x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (velocity_bound x) _))
    fun _ _ _ ⟨_,_,_,_,_,_,_,_,t⟩ _ fits =>
      let h := velocity_sound t fits
      ⟨rfl, h, spec_posterior_posDef h⟩

#print axioms velocity_master
end Imu
