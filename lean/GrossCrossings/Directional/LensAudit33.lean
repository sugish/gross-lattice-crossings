import GrossCrossings.Directional.LensClifford33
import GrossCrossings.Directional.LensComplement33
import GrossCrossings.Directional.LensFixed33
import GrossCrossings.Directional.LensFrameStable33
import GrossCrossings.Directional.LensIdeal33
import GrossCrossings.Directional.LensIdealRel33
import GrossCrossings.Directional.LensInterval33
import GrossCrossings.Directional.LensKoszul33
import GrossCrossings.Directional.LensMark33
import GrossCrossings.Directional.LensOrder33
import GrossCrossings.Directional.LensPad33
import GrossCrossings.Directional.LensRamified33
import GrossCrossings.Directional.LensRel33
import GrossCrossings.Directional.LensRep33
import GrossCrossings.Directional.LensSparse33
import GrossCrossings.Directional.LensSplit33
import GrossCrossings.Directional.LensSum33
import GrossCrossings.Directional.LensUnified33
import GrossCrossings.Directional.LensVanishPower33
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensClifford33,
                `GrossCrossings.Directional.LensComplement33,
                `GrossCrossings.Directional.LensFixed33,
                `GrossCrossings.Directional.LensFrameStable33,
                `GrossCrossings.Directional.LensIdeal33,
                `GrossCrossings.Directional.LensIdealRel33,
                `GrossCrossings.Directional.LensInterval33,
                `GrossCrossings.Directional.LensKoszul33,
                `GrossCrossings.Directional.LensMark33,
                `GrossCrossings.Directional.LensOrder33,
                `GrossCrossings.Directional.LensPad33,
                `GrossCrossings.Directional.LensRamified33,
                `GrossCrossings.Directional.LensRel33,
                `GrossCrossings.Directional.LensRep33,
                `GrossCrossings.Directional.LensSparse33,
                `GrossCrossings.Directional.LensSplit33,
                `GrossCrossings.Directional.LensSum33,
                `GrossCrossings.Directional.LensUnified33,
                `GrossCrossings.Directional.LensVanishPower33]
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

#print axioms GrossCrossings.Directional.LensInterval33.first_block
#print axioms GrossCrossings.Directional.LensInterval33.not_strict
#print axioms GrossCrossings.Directional.LensInterval33.next_jump
#print axioms GrossCrossings.Directional.LensOrder33.at_power
#print axioms GrossCrossings.Directional.LensSparse33.unbounded
#print axioms GrossCrossings.Directional.LensFixed33.unbounded
#print axioms GrossCrossings.Directional.LensInterval33.flat_and_unbounded
