import GrossCrossings.Directional.DigitExclusion60
import GrossCrossings.Directional.LensDeltaDiv60
import GrossCrossings.Directional.LensGammaExponent60
import GrossCrossings.Directional.LensGammaLower60
import GrossCrossings.Directional.LensGammaPeak60
import GrossCrossings.Directional.LensGammaPow60
import GrossCrossings.Directional.LensGammaSplit60
import GrossCrossings.Directional.LensGammaStep60
import GrossCrossings.Directional.LensGammaSum60
import GrossCrossings.Directional.LensGammaUpper60
import GrossCrossings.Directional.LensGamma60
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.DigitExclusion60,
                `GrossCrossings.Directional.LensDeltaDiv60,
                `GrossCrossings.Directional.LensGammaExponent60,
                `GrossCrossings.Directional.LensGammaLower60,
                `GrossCrossings.Directional.LensGammaPeak60,
                `GrossCrossings.Directional.LensGammaPow60,
                `GrossCrossings.Directional.LensGammaSplit60,
                `GrossCrossings.Directional.LensGammaStep60,
                `GrossCrossings.Directional.LensGammaSum60,
                `GrossCrossings.Directional.LensGammaUpper60,
                `GrossCrossings.Directional.LensGamma60]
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

#print axioms GrossCrossings.Directional.LensGamma60.nested
#print axioms GrossCrossings.Directional.LensGamma60.rejected_iff
#print axioms GrossCrossings.Directional.LensGamma60.selected_iff
