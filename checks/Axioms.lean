import Imu
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    unless (`Imu).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    count := count + 1
    for ax in ← collectAxioms n do
      unless allowed.contains ax do
        throwError "{n} uses the unapproved axiom {ax}"
      used := used.insert ax
  if count == 0 then throwError "The audit found no Imu declarations"
  logInfo m!"Checked {count} Imu declarations.  Axioms used: {used.toList}"
