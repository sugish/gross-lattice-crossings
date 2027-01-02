import GrossCrossings.Directional.LensDualSymmetry52
import GrossCrossings.Directional.LensDualSymmetry52Levels
import GrossCrossings.Directional.LensDualSymmetry52Sharp
import GrossCrossings.Directional.LensJumpDensity52
import GrossCrossings.Directional.LensMeanJump52
import GrossCrossings.Directional.LensPlanner52
import GrossCrossings.Directional.LensPlannerPair52
import GrossCrossings.Directional.LensPlannerRoot52
import GrossCrossings.Directional.LensPlannerWeight52
import GrossCrossings.Directional.LensRelative52
import GrossCrossings.Directional.LensSlope52
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensDualSymmetry52,
                `GrossCrossings.Directional.LensDualSymmetry52Levels,
                `GrossCrossings.Directional.LensDualSymmetry52Sharp,
                `GrossCrossings.Directional.LensJumpDensity52,
                `GrossCrossings.Directional.LensMeanJump52,
                `GrossCrossings.Directional.LensPlanner52,
                `GrossCrossings.Directional.LensPlannerPair52,
                `GrossCrossings.Directional.LensPlannerRoot52,
                `GrossCrossings.Directional.LensPlannerWeight52,
                `GrossCrossings.Directional.LensRelative52,
                `GrossCrossings.Directional.LensSlope52]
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

#print axioms GrossCrossings.Directional.LensJumpDensity52.lower_density
#print axioms GrossCrossings.Directional.LensMeanJump52.total_lower
#print axioms GrossCrossings.Directional.LensMeanJump52.average_diverges
#print axioms GrossCrossings.Directional.LensSlope52.cut_slope
#print axioms GrossCrossings.Directional.LensSlope52.limsup_jump_of_predecessor
#print axioms GrossCrossings.Directional.LensDualSymmetry52.Change.exact_criterion
#print axioms GrossCrossings.Directional.LensPlanner52.tc_iff_axial
#print axioms GrossCrossings.Directional.LensPlanner52.tc_iff_section
#print axioms GrossCrossings.Directional.LensRelative52.no_coefficients
#print axioms GrossCrossings.Directional.LensRelative52.five
