import GrossCrossings.Directional.LensAddition44
import GrossCrossings.Directional.LensBased44
import GrossCrossings.Directional.LensBasedInverse44
import GrossCrossings.Directional.LensBinary44
import GrossCrossings.Directional.LensClassPower44
import GrossCrossings.Directional.LensClassSum44
import GrossCrossings.Directional.LensFoldPath44
import GrossCrossings.Directional.LensFoldSum44
import GrossCrossings.Directional.LensHemisphere44
import GrossCrossings.Directional.LensInverse44
import GrossCrossings.Directional.LensKernel44
import GrossCrossings.Directional.LensLiftSteps44
import GrossCrossings.Directional.LensMirror44
import GrossCrossings.Directional.LensMixed44
import GrossCrossings.Directional.LensMixedRep44
import GrossCrossings.Directional.LensMixedTorsion44
import GrossCrossings.Directional.LensMixedTransfer44
import GrossCrossings.Directional.LensPairFoldClass44
import GrossCrossings.Directional.LensPairTop44
import GrossCrossings.Directional.LensPiece44
import GrossCrossings.Directional.LensRaiseClass44
import GrossCrossings.Directional.LensRestrictClass44
import GrossCrossings.Directional.LensRoom44
import GrossCrossings.Directional.LensShiftCap44
import GrossCrossings.Directional.LensStrideTransfer44
import GrossCrossings.Directional.LensSupportAdd44
import GrossCrossings.Directional.LensSupportNeg44
import GrossCrossings.Directional.LensThinAtlas44
import GrossCrossings.Directional.LensThinLabels44
import GrossCrossings.Directional.LensTripleChoice44
import GrossCrossings.Directional.LensTuple44
import GrossCrossings.Directional.LensTupleAction44
import GrossCrossings.Directional.LensTupleAtlas44
import GrossCrossings.Directional.LensTupleClear44
import GrossCrossings.Directional.LensTupleDomain44
import GrossCrossings.Directional.LensTupleRelative44
import GrossCrossings.Directional.LensWedgeUnique44
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAddition44,
                `GrossCrossings.Directional.LensBased44,
                `GrossCrossings.Directional.LensBasedInverse44,
                `GrossCrossings.Directional.LensBinary44,
                `GrossCrossings.Directional.LensClassPower44,
                `GrossCrossings.Directional.LensClassSum44,
                `GrossCrossings.Directional.LensFoldPath44,
                `GrossCrossings.Directional.LensFoldSum44,
                `GrossCrossings.Directional.LensHemisphere44,
                `GrossCrossings.Directional.LensInverse44,
                `GrossCrossings.Directional.LensKernel44,
                `GrossCrossings.Directional.LensLiftSteps44,
                `GrossCrossings.Directional.LensMirror44,
                `GrossCrossings.Directional.LensMixed44,
                `GrossCrossings.Directional.LensMixedRep44,
                `GrossCrossings.Directional.LensMixedTorsion44,
                `GrossCrossings.Directional.LensMixedTransfer44,
                `GrossCrossings.Directional.LensPairFoldClass44,
                `GrossCrossings.Directional.LensPairTop44,
                `GrossCrossings.Directional.LensPiece44,
                `GrossCrossings.Directional.LensRaiseClass44,
                `GrossCrossings.Directional.LensRestrictClass44,
                `GrossCrossings.Directional.LensRoom44,
                `GrossCrossings.Directional.LensShiftCap44,
                `GrossCrossings.Directional.LensStrideTransfer44,
                `GrossCrossings.Directional.LensSupportAdd44,
                `GrossCrossings.Directional.LensSupportNeg44,
                `GrossCrossings.Directional.LensThinAtlas44,
                `GrossCrossings.Directional.LensThinLabels44,
                `GrossCrossings.Directional.LensTripleChoice44,
                `GrossCrossings.Directional.LensTuple44,
                `GrossCrossings.Directional.LensTupleAction44,
                `GrossCrossings.Directional.LensTupleAtlas44,
                `GrossCrossings.Directional.LensTupleClear44,
                `GrossCrossings.Directional.LensTupleDomain44,
                `GrossCrossings.Directional.LensTupleRelative44,
                `GrossCrossings.Directional.LensWedgeUnique44]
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

#print axioms GrossCrossings.Directional.LensTuple44.relative
#print axioms GrossCrossings.Directional.LensWedgeUnique44.unique
#print axioms GrossCrossings.Directional.LensAddition44.addition
#print axioms GrossCrossings.Directional.LensAddition44.copies
#print axioms GrossCrossings.Directional.LensPiece44.zsmul
#print axioms GrossCrossings.Directional.LensClassPower44.powers
#print axioms GrossCrossings.Directional.LensMixedTorsion44.mixed
#print axioms GrossCrossings.Directional.LensMixedTorsion44.cancel
#print axioms GrossCrossings.Directional.LensKernel44.mem_ker_iff_exists
#print axioms GrossCrossings.Directional.LensStrideTransfer44.powers
