import GrossCrossings.Directional.LensAdvance54
import GrossCrossings.Directional.LensAdvanceDelta54
import GrossCrossings.Directional.LensAdvanceFull54
import GrossCrossings.Directional.LensAdvanceLeft54
import GrossCrossings.Directional.LensAdvanceLift54
import GrossCrossings.Directional.LensAdvanceMinus54
import GrossCrossings.Directional.LensAdvancePlus54
import GrossCrossings.Directional.LensAdvancePrime54
import GrossCrossings.Directional.LensAdvanceRight54
import GrossCrossings.Directional.LensAdvanceSelected54
import GrossCrossings.Directional.LensStop53
import GrossCrossings.Directional.LensStopCenter53
import GrossCrossings.Directional.LensStopConvolution53
import GrossCrossings.Directional.LensStopFull53
import GrossCrossings.Directional.LensStopLeft53
import GrossCrossings.Directional.LensStopLift53
import GrossCrossings.Directional.LensStopNumbers53
import GrossCrossings.Directional.LensStopPowers53
import GrossCrossings.Directional.LensStopProduct53
import GrossCrossings.Directional.LensStopRight53
import GrossCrossings.Directional.LensStopRows53
import GrossCrossings.Directional.LensStopShift53
import GrossCrossings.Directional.LensStopTerm53
import GrossCrossings.Directional.LensStopThreshold53
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAdvance54,
                `GrossCrossings.Directional.LensAdvanceDelta54,
                `GrossCrossings.Directional.LensAdvanceFull54,
                `GrossCrossings.Directional.LensAdvanceLeft54,
                `GrossCrossings.Directional.LensAdvanceLift54,
                `GrossCrossings.Directional.LensAdvanceMinus54,
                `GrossCrossings.Directional.LensAdvancePlus54,
                `GrossCrossings.Directional.LensAdvancePrime54,
                `GrossCrossings.Directional.LensAdvanceRight54,
                `GrossCrossings.Directional.LensAdvanceSelected54,
                `GrossCrossings.Directional.LensStop53,
                `GrossCrossings.Directional.LensStopCenter53,
                `GrossCrossings.Directional.LensStopConvolution53,
                `GrossCrossings.Directional.LensStopFull53,
                `GrossCrossings.Directional.LensStopLeft53,
                `GrossCrossings.Directional.LensStopLift53,
                `GrossCrossings.Directional.LensStopNumbers53,
                `GrossCrossings.Directional.LensStopPowers53,
                `GrossCrossings.Directional.LensStopProduct53,
                `GrossCrossings.Directional.LensStopRight53,
                `GrossCrossings.Directional.LensStopRows53,
                `GrossCrossings.Directional.LensStopShift53,
                `GrossCrossings.Directional.LensStopTerm53,
                `GrossCrossings.Directional.LensStopThreshold53]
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

#print axioms GrossCrossings.Directional.LensStop53.last_failure
#print axioms GrossCrossings.Directional.LensStop53.last_full
#print axioms GrossCrossings.Directional.LensStop53.five_full
#print axioms GrossCrossings.Directional.LensStop53.cube_comparison
#print axioms GrossCrossings.Directional.LensAdvance54.system_succ
#print axioms GrossCrossings.Directional.LensAdvance54.solvable_iff
#print axioms GrossCrossings.Directional.LensAdvance54.five_iff
#print axioms GrossCrossings.Directional.LensAdvance54.prime_system
