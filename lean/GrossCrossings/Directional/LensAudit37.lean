import GrossCrossings.Directional.LensBand37
import GrossCrossings.Directional.LensBorsuk37
import GrossCrossings.Directional.LensBridge37
import GrossCrossings.Directional.LensCellular37
import GrossCrossings.Directional.LensCenter37
import GrossCrossings.Directional.LensChart37
import GrossCrossings.Directional.LensCompact37
import GrossCrossings.Directional.LensCost37
import GrossCrossings.Directional.LensCover37
import GrossCrossings.Directional.LensCut37
import GrossCrossings.Directional.LensDigits37
import GrossCrossings.Directional.LensDouble37
import GrossCrossings.Directional.LensExact37
import GrossCrossings.Directional.LensExtend37
import GrossCrossings.Directional.LensFlag37
import GrossCrossings.Directional.LensFold37
import GrossCrossings.Directional.LensGuard37
import GrossCrossings.Directional.LensHeight37
import GrossCrossings.Directional.LensLocal37
import GrossCrossings.Directional.LensMove37
import GrossCrossings.Directional.LensPlateau37
import GrossCrossings.Directional.LensPrimary37
import GrossCrossings.Directional.LensProtect37
import GrossCrossings.Directional.LensRaise37
import GrossCrossings.Directional.LensResidual37
import GrossCrossings.Directional.LensSigned37
import GrossCrossings.Directional.LensSlices37
import GrossCrossings.Directional.LensSmooth37
import GrossCrossings.Directional.LensSum37
import GrossCrossings.Directional.LensTagged37
import GrossCrossings.Directional.LensThreshold37
import GrossCrossings.Directional.LensTietze37
import GrossCrossings.Directional.LensTilt37
import GrossCrossings.Directional.LensWeight37
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensBand37,
                `GrossCrossings.Directional.LensBorsuk37,
                `GrossCrossings.Directional.LensBridge37,
                `GrossCrossings.Directional.LensCellular37,
                `GrossCrossings.Directional.LensCenter37,
                `GrossCrossings.Directional.LensChart37,
                `GrossCrossings.Directional.LensCompact37,
                `GrossCrossings.Directional.LensCost37,
                `GrossCrossings.Directional.LensCover37,
                `GrossCrossings.Directional.LensCut37,
                `GrossCrossings.Directional.LensDigits37,
                `GrossCrossings.Directional.LensDouble37,
                `GrossCrossings.Directional.LensExact37,
                `GrossCrossings.Directional.LensExtend37,
                `GrossCrossings.Directional.LensFlag37,
                `GrossCrossings.Directional.LensFold37,
                `GrossCrossings.Directional.LensGuard37,
                `GrossCrossings.Directional.LensHeight37,
                `GrossCrossings.Directional.LensLocal37,
                `GrossCrossings.Directional.LensMove37,
                `GrossCrossings.Directional.LensPlateau37,
                `GrossCrossings.Directional.LensPrimary37,
                `GrossCrossings.Directional.LensProtect37,
                `GrossCrossings.Directional.LensRaise37,
                `GrossCrossings.Directional.LensResidual37,
                `GrossCrossings.Directional.LensSigned37,
                `GrossCrossings.Directional.LensSlices37,
                `GrossCrossings.Directional.LensSmooth37,
                `GrossCrossings.Directional.LensSum37,
                `GrossCrossings.Directional.LensTagged37,
                `GrossCrossings.Directional.LensThreshold37,
                `GrossCrossings.Directional.LensTietze37,
                `GrossCrossings.Directional.LensTilt37,
                `GrossCrossings.Directional.LensWeight37]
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

#print axioms GrossCrossings.Directional.LensPlateau37.formula
#print axioms GrossCrossings.Directional.LensExact37.jump
#print axioms GrossCrossings.Directional.LensExact37.infinite
#print axioms GrossCrossings.Directional.LensBand37.frame
#print axioms GrossCrossings.Directional.LensBridge37.iff_section
#print axioms GrossCrossings.Directional.LensResidual37.Patch.difference
#print axioms GrossCrossings.Directional.LensCellular37.Model.zero
#print axioms GrossCrossings.Directional.LensCellular37.unbounded
