import GrossCrossings.Directional.LensBand45
import GrossCrossings.Directional.LensBridge45
import GrossCrossings.Directional.LensChart45
import GrossCrossings.Directional.LensCompare45
import GrossCrossings.Directional.LensCriterion45
import GrossCrossings.Directional.LensFactor45
import GrossCrossings.Directional.LensFamily45
import GrossCrossings.Directional.LensLabels45
import GrossCrossings.Directional.LensLocalCompare45
import GrossCrossings.Directional.LensModel45
import GrossCrossings.Directional.LensNear45
import GrossCrossings.Directional.LensOpenPencil45
import GrossCrossings.Directional.LensPaths45
import GrossCrossings.Directional.LensPencil45
import GrossCrossings.Directional.LensPure45
import GrossCrossings.Directional.LensUntwist45
import GrossCrossings.Directional.LensWedges45
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensBand45,
                `GrossCrossings.Directional.LensBridge45,
                `GrossCrossings.Directional.LensChart45,
                `GrossCrossings.Directional.LensCompare45,
                `GrossCrossings.Directional.LensCriterion45,
                `GrossCrossings.Directional.LensFactor45,
                `GrossCrossings.Directional.LensFamily45,
                `GrossCrossings.Directional.LensLabels45,
                `GrossCrossings.Directional.LensLocalCompare45,
                `GrossCrossings.Directional.LensModel45,
                `GrossCrossings.Directional.LensNear45,
                `GrossCrossings.Directional.LensOpenPencil45,
                `GrossCrossings.Directional.LensPaths45,
                `GrossCrossings.Directional.LensPencil45,
                `GrossCrossings.Directional.LensPure45,
                `GrossCrossings.Directional.LensUntwist45,
                `GrossCrossings.Directional.LensWedges45]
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

#print axioms GrossCrossings.Directional.LensFamily45.family
#print axioms GrossCrossings.Directional.LensLabels45.labels
#print axioms GrossCrossings.Directional.LensLocalCompare45.local_compare
#print axioms GrossCrossings.Directional.LensCriterion45.pole
#print axioms GrossCrossings.Directional.LensCriterion45.family
#print axioms GrossCrossings.Directional.LensCriterion45.onFaces
#print axioms GrossCrossings.Directional.LensCriterion45.unbounded
