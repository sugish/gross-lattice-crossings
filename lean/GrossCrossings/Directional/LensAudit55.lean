import GrossCrossings.Directional.LensConeAction59
import GrossCrossings.Directional.LensConeBase59
import GrossCrossings.Directional.LensConeBoundary59
import GrossCrossings.Directional.LensConeDisk59
import GrossCrossings.Directional.LensConeEmbed59
import GrossCrossings.Directional.LensConeFiber59
import GrossCrossings.Directional.LensConeImage59
import GrossCrossings.Directional.LensConeModel59
import GrossCrossings.Directional.LensConeMove59
import GrossCrossings.Directional.LensConeNorm59
import GrossCrossings.Directional.LensConeOpen59
import GrossCrossings.Directional.LensConePhase59
import GrossCrossings.Directional.LensConeProject59
import GrossCrossings.Directional.LensConeRoot59
import GrossCrossings.Directional.LensConeSection59
import GrossCrossings.Directional.LensConeSeparate59
import GrossCrossings.Directional.LensConeSurj59
import GrossCrossings.Directional.LensConeTensor59
import GrossCrossings.Directional.LensConeTransfer59
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensConeAction59,
                `GrossCrossings.Directional.LensConeBase59,
                `GrossCrossings.Directional.LensConeBoundary59,
                `GrossCrossings.Directional.LensConeDisk59,
                `GrossCrossings.Directional.LensConeEmbed59,
                `GrossCrossings.Directional.LensConeFiber59,
                `GrossCrossings.Directional.LensConeImage59,
                `GrossCrossings.Directional.LensConeModel59,
                `GrossCrossings.Directional.LensConeMove59,
                `GrossCrossings.Directional.LensConeNorm59,
                `GrossCrossings.Directional.LensConeOpen59,
                `GrossCrossings.Directional.LensConePhase59,
                `GrossCrossings.Directional.LensConeProject59,
                `GrossCrossings.Directional.LensConeRoot59,
                `GrossCrossings.Directional.LensConeSection59,
                `GrossCrossings.Directional.LensConeSeparate59,
                `GrossCrossings.Directional.LensConeSurj59,
                `GrossCrossings.Directional.LensConeTensor59,
                `GrossCrossings.Directional.LensConeTransfer59]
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

#print axioms GrossCrossings.Directional.LensCone59.of_section
#print axioms GrossCrossings.Directional.LensCone59.on_intersection
#print axioms GrossCrossings.Directional.LensCone59.extend_section
#print axioms GrossCrossings.Directional.LensCone59.tensor_zero_iff
#print axioms GrossCrossings.Directional.LensCone59.closed_embedding
#print axioms GrossCrossings.Directional.LensCone59.image_iff
#print axioms GrossCrossings.Directional.LensCone59.section_class
