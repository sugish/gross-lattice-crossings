import GrossCrossings.Directional.LensArrays36
import GrossCrossings.Directional.LensCancel36
import GrossCrossings.Directional.LensCellDims36
import GrossCrossings.Directional.LensConvolution36
import GrossCrossings.Directional.LensCyclic36
import GrossCrossings.Directional.LensGraded36
import GrossCrossings.Directional.LensIdeal36
import GrossCrossings.Directional.LensLeading36
import GrossCrossings.Directional.LensObstruction36
import GrossCrossings.Directional.LensPad36
import GrossCrossings.Directional.LensPoles36
import GrossCrossings.Directional.LensPure36
import GrossCrossings.Directional.LensRadial36
import GrossCrossings.Directional.LensRectFrame36
import GrossCrossings.Directional.LensRepeat36
import GrossCrossings.Directional.LensSection36
import GrossCrossings.Directional.LensSelector36
import GrossCrossings.Directional.LensSkeleton36
import GrossCrossings.Directional.LensTwist36
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensArrays36,
                `GrossCrossings.Directional.LensCancel36,
                `GrossCrossings.Directional.LensCellDims36,
                `GrossCrossings.Directional.LensConvolution36,
                `GrossCrossings.Directional.LensCyclic36,
                `GrossCrossings.Directional.LensGraded36,
                `GrossCrossings.Directional.LensIdeal36,
                `GrossCrossings.Directional.LensLeading36,
                `GrossCrossings.Directional.LensObstruction36,
                `GrossCrossings.Directional.LensPad36,
                `GrossCrossings.Directional.LensPoles36,
                `GrossCrossings.Directional.LensPure36,
                `GrossCrossings.Directional.LensRadial36,
                `GrossCrossings.Directional.LensRectFrame36,
                `GrossCrossings.Directional.LensRepeat36,
                `GrossCrossings.Directional.LensSection36,
                `GrossCrossings.Directional.LensSelector36,
                `GrossCrossings.Directional.LensSkeleton36,
                `GrossCrossings.Directional.LensTwist36]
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

#print axioms GrossCrossings.Directional.LensRepeat36.all_powers
#print axioms GrossCrossings.Directional.LensRepeat36.gap_of_multiple
#print axioms GrossCrossings.Directional.LensSkeleton36.block
#print axioms GrossCrossings.Directional.LensSkeleton36.rectangle
#print axioms GrossCrossings.Directional.LensGraded36.cyclic_linear
#print axioms GrossCrossings.Directional.LensSection36.difference_iff
#print axioms GrossCrossings.Directional.LensPoles36.difference
