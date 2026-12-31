import GrossCrossings.Directional.LensMinowa30
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensPrism30,
                `GrossCrossings.Directional.LensSphere30,
                `GrossCrossings.Directional.LensTC30,
                `GrossCrossings.Directional.LensCubeRoot30,
                `GrossCrossings.Directional.LensSegment30,
                `GrossCrossings.Directional.LensCross30,
                `GrossCrossings.Directional.LensCharts30,
                `GrossCrossings.Directional.LensGluing30,
                `GrossCrossings.Directional.LensUpper30,
                `GrossCrossings.Directional.LensEmbed30,
                `GrossCrossings.Directional.LensMotionLabel30,
                `GrossCrossings.Directional.LensColors30,
                `GrossCrossings.Directional.LensPick30,
                `GrossCrossings.Directional.LensShrink30,
                `GrossCrossings.Directional.LensCells30,
                `GrossCrossings.Directional.LensActions30,
                `GrossCrossings.Directional.LensChain30,
                `GrossCrossings.Directional.LensFlag30,
                `GrossCrossings.Directional.LensSupport30,
                `GrossCrossings.Directional.LensGridBoundary30,
                `GrossCrossings.Directional.LensFill30,
                `GrossCrossings.Directional.LensGrid30,
                `GrossCrossings.Directional.LensMotionColorLift30,
                `GrossCrossings.Directional.LensEvaluation30,
                `GrossCrossings.Directional.LensObstruction30,
                `GrossCrossings.Directional.LensMinowa30]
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

#print axioms GrossCrossings.Directional.LensMinowa30.plateau
#print axioms GrossCrossings.Directional.LensMinowa30.counterexample
