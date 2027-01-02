import GrossCrossings.Directional.LensDirect46All
import GrossCrossings.Directional.LensDirect46Low
import GrossCrossings.Directional.LensDirect46LowEnds
import GrossCrossings.Directional.LensDirect46LowRow
import GrossCrossings.Directional.LensDirect46LowSix
import GrossCrossings.Directional.LensDirect46LowTest
import GrossCrossings.Directional.LensLowCheck52
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensDirect46All,
                `GrossCrossings.Directional.LensDirect46Low,
                `GrossCrossings.Directional.LensDirect46LowEnds,
                `GrossCrossings.Directional.LensDirect46LowRow,
                `GrossCrossings.Directional.LensDirect46LowSix,
                `GrossCrossings.Directional.LensDirect46LowTest,
                `GrossCrossings.Directional.LensLowCheck52]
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

#print axioms GrossCrossings.Directional.LensDirect46.all_iff
#print axioms GrossCrossings.Directional.LensDirect46.all_direct
#print axioms GrossCrossings.Directional.LensDirect46.witness_iff
#print axioms GrossCrossings.Directional.LensDirect46.all_last
#print axioms GrossCrossings.Directional.LensLowCheck52.earlier
#print axioms GrossCrossings.Directional.LensLowCheck52.direct_hit
