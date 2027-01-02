import GrossCrossings.Directional.LensMVBase57
import GrossCrossings.Directional.LensMVClass57
import GrossCrossings.Directional.LensMVCriterion58
import GrossCrossings.Directional.LensMVDiv58
import GrossCrossings.Directional.LensMVEdge58
import GrossCrossings.Directional.LensMVEquiv57
import GrossCrossings.Directional.LensMVExample58
import GrossCrossings.Directional.LensMVExampleRight58
import GrossCrossings.Directional.LensMVFirst58
import GrossCrossings.Directional.LensMVForget57
import GrossCrossings.Directional.LensMVFull57
import GrossCrossings.Directional.LensMVPower57
import GrossCrossings.Directional.LensMVRecover58
import GrossCrossings.Directional.LensMVSecond58
import GrossCrossings.Directional.LensMVTimes57
import GrossCrossings.Directional.LensPolyBase56
import GrossCrossings.Directional.LensPolyBin56
import GrossCrossings.Directional.LensPolyBridge56
import GrossCrossings.Directional.LensPolyFull56
import GrossCrossings.Directional.LensPolyLift56
import GrossCrossings.Directional.LensPolyLower56
import GrossCrossings.Directional.LensPolyMon56
import GrossCrossings.Directional.LensPolyPack56
import GrossCrossings.Directional.LensPolyPower56
import GrossCrossings.Directional.LensPolyRange56
import GrossCrossings.Directional.LensPolySmall56
import GrossCrossings.Directional.LensPolySub56
import GrossCrossings.Directional.LensPolySum56
import GrossCrossings.Directional.LensPolyTimes56
import GrossCrossings.Directional.LensPolyTotal56
import GrossCrossings.Directional.LensPolyZero56
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensMVBase57,
                `GrossCrossings.Directional.LensMVClass57,
                `GrossCrossings.Directional.LensMVCriterion58,
                `GrossCrossings.Directional.LensMVDiv58,
                `GrossCrossings.Directional.LensMVEdge58,
                `GrossCrossings.Directional.LensMVEquiv57,
                `GrossCrossings.Directional.LensMVExample58,
                `GrossCrossings.Directional.LensMVExampleRight58,
                `GrossCrossings.Directional.LensMVFirst58,
                `GrossCrossings.Directional.LensMVForget57,
                `GrossCrossings.Directional.LensMVFull57,
                `GrossCrossings.Directional.LensMVPower57,
                `GrossCrossings.Directional.LensMVRecover58,
                `GrossCrossings.Directional.LensMVSecond58,
                `GrossCrossings.Directional.LensMVTimes57,
                `GrossCrossings.Directional.LensPolyBase56,
                `GrossCrossings.Directional.LensPolyBin56,
                `GrossCrossings.Directional.LensPolyBridge56,
                `GrossCrossings.Directional.LensPolyFull56,
                `GrossCrossings.Directional.LensPolyLift56,
                `GrossCrossings.Directional.LensPolyLower56,
                `GrossCrossings.Directional.LensPolyMon56,
                `GrossCrossings.Directional.LensPolyPack56,
                `GrossCrossings.Directional.LensPolyPower56,
                `GrossCrossings.Directional.LensPolyRange56,
                `GrossCrossings.Directional.LensPolySmall56,
                `GrossCrossings.Directional.LensPolySub56,
                `GrossCrossings.Directional.LensPolySum56,
                `GrossCrossings.Directional.LensPolyTimes56,
                `GrossCrossings.Directional.LensPolyTotal56,
                `GrossCrossings.Directional.LensPolyZero56]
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

#print axioms GrossCrossings.Directional.LensPoly56.total_coeff
#print axioms GrossCrossings.Directional.LensPoly56.classification
#print axioms GrossCrossings.Directional.LensPoly56.pass_iff
#print axioms GrossCrossings.Directional.LensMV57.class_range
#print axioms GrossCrossings.Directional.LensMV57.to_section_lift
#print axioms GrossCrossings.Directional.LensMV57.five
#print axioms GrossCrossings.Directional.LensMV58.equality
#print axioms GrossCrossings.Directional.LensMV58.interior
#print axioms GrossCrossings.Directional.LensMV58.edge_needed
#print axioms GrossCrossings.Directional.LensMV58.other_edge_needed
