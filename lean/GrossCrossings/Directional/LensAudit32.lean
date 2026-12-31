import GrossCrossings.Directional.LensAlign32
import GrossCrossings.Directional.LensCancel32
import GrossCrossings.Directional.LensCarry32
import GrossCrossings.Directional.LensCeiling32
import GrossCrossings.Directional.LensCells32
import GrossCrossings.Directional.LensChain32
import GrossCrossings.Directional.LensColors32
import GrossCrossings.Directional.LensColumn32
import GrossCrossings.Directional.LensDrop32
import GrossCrossings.Directional.LensEvaluation32
import GrossCrossings.Directional.LensFill32
import GrossCrossings.Directional.LensFlag32
import GrossCrossings.Directional.LensGrid32
import GrossCrossings.Directional.LensGridBoundary32
import GrossCrossings.Directional.LensInverse32
import GrossCrossings.Directional.LensLabels32
import GrossCrossings.Directional.LensLower32
import GrossCrossings.Directional.LensPick32
import GrossCrossings.Directional.LensPowers32
import GrossCrossings.Directional.LensPrism32
import GrossCrossings.Directional.LensRectangle32
import GrossCrossings.Directional.LensStraighten32
import GrossCrossings.Directional.LensSupport32
import GrossCrossings.Directional.LensVanish32
import GrossCrossings.Directional.LensSamples31
import GrossCrossings.Directional.LensSampleMap31
import GrossCrossings.Directional.LensCircle31
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAlign32,
                `GrossCrossings.Directional.LensCancel32,
                `GrossCrossings.Directional.LensCarry32,
                `GrossCrossings.Directional.LensCeiling32,
                `GrossCrossings.Directional.LensCells32,
                `GrossCrossings.Directional.LensChain32,
                `GrossCrossings.Directional.LensColors32,
                `GrossCrossings.Directional.LensColumn32,
                `GrossCrossings.Directional.LensDrop32,
                `GrossCrossings.Directional.LensEvaluation32,
                `GrossCrossings.Directional.LensFill32,
                `GrossCrossings.Directional.LensFlag32,
                `GrossCrossings.Directional.LensGrid32,
                `GrossCrossings.Directional.LensGridBoundary32,
                `GrossCrossings.Directional.LensInverse32,
                `GrossCrossings.Directional.LensLabels32,
                `GrossCrossings.Directional.LensLower32,
                `GrossCrossings.Directional.LensPick32,
                `GrossCrossings.Directional.LensPowers32,
                `GrossCrossings.Directional.LensPrism32,
                `GrossCrossings.Directional.LensRectangle32,
                `GrossCrossings.Directional.LensStraighten32,
                `GrossCrossings.Directional.LensSupport32,
                `GrossCrossings.Directional.LensVanish32,
                `GrossCrossings.Directional.LensSamples31,
                `GrossCrossings.Directional.LensSampleMap31,
                `GrossCrossings.Directional.LensCircle31]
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

#print axioms GrossCrossings.Directional.LensPowers32.at_powers
#print axioms GrossCrossings.Directional.LensLower32.farber_grant
#print axioms GrossCrossings.Directional.LensCeiling32.ceiling
#print axioms GrossCrossings.Directional.LensCancel32.frame
#print axioms GrossCrossings.Directional.LensPowers32.unbounded
