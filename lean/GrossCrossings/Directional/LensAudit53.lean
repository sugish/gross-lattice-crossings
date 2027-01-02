import GrossCrossings.Directional.LensSquareBound55
import GrossCrossings.Directional.LensSquareData55
import GrossCrossings.Directional.LensSquareDiv55
import GrossCrossings.Directional.LensSquareFirst55
import GrossCrossings.Directional.LensSquareFlat55
import GrossCrossings.Directional.LensSquareFull55
import GrossCrossings.Directional.LensSquareHigh55
import GrossCrossings.Directional.LensSquareLow55
import GrossCrossings.Directional.LensSquareProduct55
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensSquareBound55,
                `GrossCrossings.Directional.LensSquareData55,
                `GrossCrossings.Directional.LensSquareDiv55,
                `GrossCrossings.Directional.LensSquareFirst55,
                `GrossCrossings.Directional.LensSquareFlat55,
                `GrossCrossings.Directional.LensSquareFull55,
                `GrossCrossings.Directional.LensSquareHigh55,
                `GrossCrossings.Directional.LensSquareLow55,
                `GrossCrossings.Directional.LensSquareProduct55]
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

#print axioms GrossCrossings.Directional.LensSquare55.data
#print axioms GrossCrossings.Directional.LensSquare55.square_cartan
#print axioms GrossCrossings.Directional.LensSquare55.square_system
#print axioms GrossCrossings.Directional.LensSquare55.small
#print axioms GrossCrossings.Directional.LensSquare55.obstruction_iff
#print axioms GrossCrossings.Directional.LensSquare55.obstruction_somewhere
