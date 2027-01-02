import GrossCrossings.Directional.LensApprox46
import GrossCrossings.Directional.LensArithmetic46
import GrossCrossings.Directional.LensBlock46
import GrossCrossings.Directional.LensBounds46
import GrossCrossings.Directional.LensCluster46
import GrossCrossings.Directional.LensCluster46Limits
import GrossCrossings.Directional.LensCombine46
import GrossCrossings.Directional.LensData46
import GrossCrossings.Directional.LensDirect46
import GrossCrossings.Directional.LensFraction46
import GrossCrossings.Directional.LensOldBound46
import GrossCrossings.Directional.LensOpt46
import GrossCrossings.Directional.LensSpecial46
import GrossCrossings.Directional.LensSpecial46Binomial
import GrossCrossings.Directional.LensSpecial46Range
import GrossCrossings.Directional.LensThreshold46
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensApprox46,
                `GrossCrossings.Directional.LensArithmetic46,
                `GrossCrossings.Directional.LensBlock46,
                `GrossCrossings.Directional.LensBounds46,
                `GrossCrossings.Directional.LensCluster46,
                `GrossCrossings.Directional.LensCluster46Limits,
                `GrossCrossings.Directional.LensCombine46,
                `GrossCrossings.Directional.LensData46,
                `GrossCrossings.Directional.LensDirect46,
                `GrossCrossings.Directional.LensFraction46,
                `GrossCrossings.Directional.LensOldBound46,
                `GrossCrossings.Directional.LensOpt46,
                `GrossCrossings.Directional.LensSpecial46,
                `GrossCrossings.Directional.LensSpecial46Binomial,
                `GrossCrossings.Directional.LensSpecial46Range,
                `GrossCrossings.Directional.LensThreshold46]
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

#print axioms GrossCrossings.Directional.LensCombine46.criterion
#print axioms GrossCrossings.Directional.LensThreshold46.thresholds
#print axioms GrossCrossings.Directional.LensArithmetic46.eventually_iff
#print axioms GrossCrossings.Directional.LensArithmetic46.family
#print axioms GrossCrossings.Directional.LensSpecial46.five
#print axioms GrossCrossings.Directional.LensDirect46.direct
#print axioms GrossCrossings.Directional.LensCluster46.cluster
