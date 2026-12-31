import GrossCrossings.Directional.LensAgreement40
import GrossCrossings.Directional.LensArity40
import GrossCrossings.Directional.LensBudget40
import GrossCrossings.Directional.LensCancel40
import GrossCrossings.Directional.LensCarrier40
import GrossCrossings.Directional.LensCarrierPath40
import GrossCrossings.Directional.LensCup40
import GrossCrossings.Directional.LensCupRestrict40
import GrossCrossings.Directional.LensDistribute40
import GrossCrossings.Directional.LensFaceProduct40
import GrossCrossings.Directional.LensFiltration40
import GrossCrossings.Directional.LensFlatten40
import GrossCrossings.Directional.LensFormal40
import GrossCrossings.Directional.LensFusion40
import GrossCrossings.Directional.LensLocalAdd40
import GrossCrossings.Directional.LensLocalData40
import GrossCrossings.Directional.LensLocalFold40
import GrossCrossings.Directional.LensLocalNorth40
import GrossCrossings.Directional.LensLocalPath40
import GrossCrossings.Directional.LensLocalSlot40
import GrossCrossings.Directional.LensLocalSmash40
import GrossCrossings.Directional.LensLocalSym40
import GrossCrossings.Directional.LensOneSlot40
import GrossCrossings.Directional.LensOrbit40
import GrossCrossings.Directional.LensOrbitAvoid40
import GrossCrossings.Directional.LensOrbitBatch40
import GrossCrossings.Directional.LensOrbitCap40
import GrossCrossings.Directional.LensOrbitFold40
import GrossCrossings.Directional.LensPaste40
import GrossCrossings.Directional.LensPeriod40
import GrossCrossings.Directional.LensPermute40
import GrossCrossings.Directional.LensPhases40
import GrossCrossings.Directional.LensPinch40
import GrossCrossings.Directional.LensProduct40
import GrossCrossings.Directional.LensRealize40
import GrossCrossings.Directional.LensRecipes40
import GrossCrossings.Directional.LensRestrict40
import GrossCrossings.Directional.LensSlot40
import GrossCrossings.Directional.LensSmash40
import GrossCrossings.Directional.LensSplit40
import GrossCrossings.Directional.LensTag40
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAgreement40,
                `GrossCrossings.Directional.LensArity40,
                `GrossCrossings.Directional.LensBudget40,
                `GrossCrossings.Directional.LensCancel40,
                `GrossCrossings.Directional.LensCarrier40,
                `GrossCrossings.Directional.LensCarrierPath40,
                `GrossCrossings.Directional.LensCup40,
                `GrossCrossings.Directional.LensCupRestrict40,
                `GrossCrossings.Directional.LensDistribute40,
                `GrossCrossings.Directional.LensFaceProduct40,
                `GrossCrossings.Directional.LensFiltration40,
                `GrossCrossings.Directional.LensFlatten40,
                `GrossCrossings.Directional.LensFormal40,
                `GrossCrossings.Directional.LensFusion40,
                `GrossCrossings.Directional.LensLocalAdd40,
                `GrossCrossings.Directional.LensLocalData40,
                `GrossCrossings.Directional.LensLocalFold40,
                `GrossCrossings.Directional.LensLocalNorth40,
                `GrossCrossings.Directional.LensLocalPath40,
                `GrossCrossings.Directional.LensLocalSlot40,
                `GrossCrossings.Directional.LensLocalSmash40,
                `GrossCrossings.Directional.LensLocalSym40,
                `GrossCrossings.Directional.LensOneSlot40,
                `GrossCrossings.Directional.LensOrbit40,
                `GrossCrossings.Directional.LensOrbitAvoid40,
                `GrossCrossings.Directional.LensOrbitBatch40,
                `GrossCrossings.Directional.LensOrbitCap40,
                `GrossCrossings.Directional.LensOrbitFold40,
                `GrossCrossings.Directional.LensPaste40,
                `GrossCrossings.Directional.LensPeriod40,
                `GrossCrossings.Directional.LensPermute40,
                `GrossCrossings.Directional.LensPhases40,
                `GrossCrossings.Directional.LensPinch40,
                `GrossCrossings.Directional.LensProduct40,
                `GrossCrossings.Directional.LensRealize40,
                `GrossCrossings.Directional.LensRecipes40,
                `GrossCrossings.Directional.LensRestrict40,
                `GrossCrossings.Directional.LensSlot40,
                `GrossCrossings.Directional.LensSmash40,
                `GrossCrossings.Directional.LensSplit40,
                `GrossCrossings.Directional.LensTag40]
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

#print axioms GrossCrossings.Directional.LensRecipes40.Chart.poles
#print axioms GrossCrossings.Directional.LensRealize40.Local.calculation
#print axioms GrossCrossings.Directional.LensRealize40.onFaces
#print axioms GrossCrossings.Directional.LensRealize40.unbounded
#print axioms GrossCrossings.Directional.LensPeriod40.nonempty_steps_iff
#print axioms GrossCrossings.Directional.LensOrbit40.least_prime_labels
