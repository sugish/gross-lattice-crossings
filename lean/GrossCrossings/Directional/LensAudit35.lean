import GrossCrossings.Directional.LensHigh35
import GrossCrossings.Directional.LensLate35
import GrossCrossings.Directional.LensNoCarry35
import GrossCrossings.Directional.LensRemainder35
import GrossCrossings.Directional.LensShift35
import GrossCrossings.Directional.LensWindow35
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensHigh35,
                `GrossCrossings.Directional.LensLate35,
                `GrossCrossings.Directional.LensNoCarry35,
                `GrossCrossings.Directional.LensRemainder35,
                `GrossCrossings.Directional.LensShift35,
                `GrossCrossings.Directional.LensWindow35]
  let mut count : Nat := 0
  for mod in mods do
    let some i := env.getModuleIdx? mod | throwError "Missing import {mod}"
    for c in env.header.moduleData[i.toNat]!.constants do
      match c with
      | .axiomInfo _ => throwError "New axiom {c.name}"
      | .thmInfo _ =>
        count := count + 1
        let deps ← collectAxioms c.name
        unless deps.all (fun d => allowed.contains d) do
          throwError "Unapproved dependencies of {c.name} are in {deps}"
      | _ => pure ()
  logInfo m!"Checked {count} theorem declarations in {mods.size} modules"

#print axioms GrossCrossings.Directional.LensWindow35.gap
#print axioms GrossCrossings.Directional.LensLate35.euler_power
#print axioms GrossCrossings.Directional.LensHigh35.high_dvd
#print axioms GrossCrossings.Directional.LensNoCarry35.not_dvd_choose
