import GrossCrossings.Directional.LensAdjust39
import GrossCrossings.Directional.LensBorsuk39
import GrossCrossings.Directional.LensCap39
import GrossCrossings.Directional.LensCapped39
import GrossCrossings.Directional.LensControl39
import GrossCrossings.Directional.LensDescent39
import GrossCrossings.Directional.LensFine39
import GrossCrossings.Directional.LensHom39
import GrossCrossings.Directional.LensMask39
import GrossCrossings.Directional.LensMilnor39
import GrossCrossings.Directional.LensNormalize39
import GrossCrossings.Directional.LensPairAvoid39
import GrossCrossings.Directional.LensPairMove39
import GrossCrossings.Directional.LensPartial39
import GrossCrossings.Directional.LensRelative39
import GrossCrossings.Directional.LensSpread39
import GrossCrossings.Directional.LensSumPath39
import GrossCrossings.Directional.LensSylow39
import GrossCrossings.Directional.LensSylowShift39
import GrossCrossings.Directional.LensTrio39
import GrossCrossings.Directional.LensTriple39
import GrossCrossings.Directional.LensWedge39
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAdjust39,
                `GrossCrossings.Directional.LensBorsuk39,
                `GrossCrossings.Directional.LensCap39,
                `GrossCrossings.Directional.LensCapped39,
                `GrossCrossings.Directional.LensControl39,
                `GrossCrossings.Directional.LensDescent39,
                `GrossCrossings.Directional.LensFine39,
                `GrossCrossings.Directional.LensHom39,
                `GrossCrossings.Directional.LensMask39,
                `GrossCrossings.Directional.LensMilnor39,
                `GrossCrossings.Directional.LensNormalize39,
                `GrossCrossings.Directional.LensPairAvoid39,
                `GrossCrossings.Directional.LensPairMove39,
                `GrossCrossings.Directional.LensPartial39,
                `GrossCrossings.Directional.LensRelative39,
                `GrossCrossings.Directional.LensSpread39,
                `GrossCrossings.Directional.LensSumPath39,
                `GrossCrossings.Directional.LensSylow39,
                `GrossCrossings.Directional.LensSylowShift39,
                `GrossCrossings.Directional.LensTrio39,
                `GrossCrossings.Directional.LensTriple39,
                `GrossCrossings.Directional.LensWedge39]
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

#print axioms GrossCrossings.Directional.LensBorsuk39.on_faces
#print axioms GrossCrossings.Directional.LensBorsuk39.unique
#print axioms GrossCrossings.Directional.LensSylow39.sylow_max
#print axioms GrossCrossings.Directional.LensSylow39.firstShift_spec
#print axioms GrossCrossings.Directional.LensMilnor39.milnor_limit
