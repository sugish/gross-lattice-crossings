import GrossCrossings.Directional.LensFace38
import GrossCrossings.Directional.LensPoleClass38
import GrossCrossings.Directional.LensResidualVector38
import GrossCrossings.Directional.LensRestriction38
import GrossCrossings.Directional.LensSliceDims38
import GrossCrossings.Directional.LensSupport38
import GrossCrossings.Directional.LensZero38
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensFace38,
                `GrossCrossings.Directional.LensPoleClass38,
                `GrossCrossings.Directional.LensResidualVector38,
                `GrossCrossings.Directional.LensRestriction38,
                `GrossCrossings.Directional.LensSliceDims38,
                `GrossCrossings.Directional.LensSupport38,
                `GrossCrossings.Directional.LensZero38]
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

#print axioms GrossCrossings.Directional.LensResidualVector38.v_eq_zero_iff
#print axioms GrossCrossings.Directional.LensZero38.zero_set
#print axioms GrossCrossings.Directional.LensFace38.homeomorph_smul
#print axioms GrossCrossings.Directional.LensZero38.dimension
#print axioms GrossCrossings.Directional.LensSupport38.fit_of_diagonal
#print axioms GrossCrossings.Directional.LensRestriction38.difference
#print axioms GrossCrossings.Directional.LensRestriction38.Calculation.equal
#print axioms GrossCrossings.Directional.LensRestriction38.unbounded
