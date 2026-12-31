import GrossCrossings.Directional.LensArbitrary34
import GrossCrossings.Directional.LensCovers34
import GrossCrossings.Directional.LensDivisor34
import GrossCrossings.Directional.LensMixed34
import GrossCrossings.Directional.LensMulti34
import GrossCrossings.Directional.LensMultiple34
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensArbitrary34,
                `GrossCrossings.Directional.LensCovers34,
                `GrossCrossings.Directional.LensDivisor34,
                `GrossCrossings.Directional.LensMixed34,
                `GrossCrossings.Directional.LensMulti34,
                `GrossCrossings.Directional.LensMultiple34]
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

#print axioms GrossCrossings.Directional.LensMixed34.unbounded
#print axioms GrossCrossings.Directional.LensMultiple34.exists_multiple
#print axioms GrossCrossings.Directional.LensArbitrary34.gap
#print axioms GrossCrossings.Directional.LensCovers34.eq_zero_of_transfers
