import GrossCrossings.Directional.LensAtlas43
import GrossCrossings.Directional.LensAtlasPair43
import GrossCrossings.Directional.LensBeforeFold43
import GrossCrossings.Directional.LensClear43
import GrossCrossings.Directional.LensClearInv43
import GrossCrossings.Directional.LensClearPair43
import GrossCrossings.Directional.LensClockPaste43
import GrossCrossings.Directional.LensCopies43
import GrossCrossings.Directional.LensEndFix43
import GrossCrossings.Directional.LensFoldNull43
import GrossCrossings.Directional.LensJoinContract43
import GrossCrossings.Directional.LensJoinDomain43
import GrossCrossings.Directional.LensJoinSheet43
import GrossCrossings.Directional.LensPairBefore43
import GrossCrossings.Directional.LensPairFold43
import GrossCrossings.Directional.LensPairTransfer43
import GrossCrossings.Directional.LensPolish43
import GrossCrossings.Directional.LensPowerSteps43
import GrossCrossings.Directional.LensPrimaryNull43
import GrossCrossings.Directional.LensPrimarySwap43
import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensProductSheet43
import GrossCrossings.Directional.LensRaiseSmall43
import GrossCrossings.Directional.LensRelativeOrbit43
import GrossCrossings.Directional.LensRestore43
import GrossCrossings.Directional.LensRetime43
import GrossCrossings.Directional.LensRival43
import GrossCrossings.Directional.LensSeparate43
import GrossCrossings.Directional.LensSheetCopies43
import GrossCrossings.Directional.LensStitch43
import GrossCrossings.Directional.LensTargetBalls43
import GrossCrossings.Directional.LensTransfer43
import GrossCrossings.Directional.LensUpstairs43
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAtlas43,
                `GrossCrossings.Directional.LensAtlasPair43,
                `GrossCrossings.Directional.LensBeforeFold43,
                `GrossCrossings.Directional.LensClear43,
                `GrossCrossings.Directional.LensClearInv43,
                `GrossCrossings.Directional.LensClearPair43,
                `GrossCrossings.Directional.LensClockPaste43,
                `GrossCrossings.Directional.LensCopies43,
                `GrossCrossings.Directional.LensEndFix43,
                `GrossCrossings.Directional.LensFoldNull43,
                `GrossCrossings.Directional.LensJoinContract43,
                `GrossCrossings.Directional.LensJoinDomain43,
                `GrossCrossings.Directional.LensJoinSheet43,
                `GrossCrossings.Directional.LensPairBefore43,
                `GrossCrossings.Directional.LensPairFold43,
                `GrossCrossings.Directional.LensPairTransfer43,
                `GrossCrossings.Directional.LensPolish43,
                `GrossCrossings.Directional.LensPowerSteps43,
                `GrossCrossings.Directional.LensPrimaryNull43,
                `GrossCrossings.Directional.LensPrimarySwap43,
                `GrossCrossings.Directional.LensProductDomain43,
                `GrossCrossings.Directional.LensProductSheet43,
                `GrossCrossings.Directional.LensRaiseSmall43,
                `GrossCrossings.Directional.LensRelativeOrbit43,
                `GrossCrossings.Directional.LensRestore43,
                `GrossCrossings.Directional.LensRetime43,
                `GrossCrossings.Directional.LensRival43,
                `GrossCrossings.Directional.LensSeparate43,
                `GrossCrossings.Directional.LensSheetCopies43,
                `GrossCrossings.Directional.LensStitch43,
                `GrossCrossings.Directional.LensTargetBalls43,
                `GrossCrossings.Directional.LensTransfer43,
                `GrossCrossings.Directional.LensUpstairs43]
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

#print axioms GrossCrossings.Directional.LensRetime43.relative
#print axioms GrossCrossings.Directional.LensSeparate43.separate
#print axioms GrossCrossings.Directional.LensSeparate43.cylinder
#print axioms GrossCrossings.Directional.LensTransfer43.step
#print axioms GrossCrossings.Directional.LensTransfer43.powers
#print axioms GrossCrossings.Directional.LensPairTransfer43.separate
#print axioms GrossCrossings.Directional.LensPairTransfer43.transfer
#print axioms GrossCrossings.Directional.LensPrimaryNull43.unit_slot_null
