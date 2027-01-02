import GrossCrossings.Directional.LensDirect46Family
import GrossCrossings.Directional.LensDirect46Level
import GrossCrossings.Directional.LensDirect46LevelSpan
import GrossCrossings.Directional.LensDirect46Pair
import GrossCrossings.Directional.LensDirect46Project
import GrossCrossings.Directional.LensDual46Direct
import GrossCrossings.Directional.LensDual46Shift
import GrossCrossings.Directional.LensVandermonde49
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensDirect46Family,
                `GrossCrossings.Directional.LensDirect46Level,
                `GrossCrossings.Directional.LensDirect46LevelSpan,
                `GrossCrossings.Directional.LensDirect46Pair,
                `GrossCrossings.Directional.LensDirect46Project,
                `GrossCrossings.Directional.LensDual46Direct,
                `GrossCrossings.Directional.LensDual46Shift,
                `GrossCrossings.Directional.LensVandermonde49]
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

#print axioms GrossCrossings.Directional.LensDirect46.span_iff_levels
#print axioms GrossCrossings.Directional.LensDirect46.levels_translate_iff
#print axioms GrossCrossings.Directional.LensDirect46.direct_iff_revVec
#print axioms GrossCrossings.Directional.LensDirect46.direct_last
#print axioms GrossCrossings.Directional.LensDirect46.family_direct_local
