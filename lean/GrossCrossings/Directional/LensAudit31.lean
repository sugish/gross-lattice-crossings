import GrossCrossings.Directional.LensAdams31
import GrossCrossings.Directional.LensAdjust31
import GrossCrossings.Directional.LensApprox31
import GrossCrossings.Directional.LensAverage31
import GrossCrossings.Directional.LensAvoid31
import GrossCrossings.Directional.LensBase31
import GrossCrossings.Directional.LensBlock31
import GrossCrossings.Directional.LensCarry31
import GrossCrossings.Directional.LensCharts31
import GrossCrossings.Directional.LensClass31
import GrossCrossings.Directional.LensCoef31
import GrossCrossings.Directional.LensComparison31
import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensDenom31
import GrossCrossings.Directional.LensDiffPlan31
import GrossCrossings.Directional.LensExpand31
import GrossCrossings.Directional.LensFrame31
import GrossCrossings.Directional.LensFrequent31
import GrossCrossings.Directional.LensFrob31
import GrossCrossings.Directional.LensGrowth31
import GrossCrossings.Directional.LensHomotopy31
import GrossCrossings.Directional.LensJump31
import GrossCrossings.Directional.LensLogMove31
import GrossCrossings.Directional.LensNil31
import GrossCrossings.Directional.LensNorm31
import GrossCrossings.Directional.LensNull31
import GrossCrossings.Directional.LensPaths31
import GrossCrossings.Directional.LensPeak31
import GrossCrossings.Directional.LensPlan31
import GrossCrossings.Directional.LensPrime31
import GrossCrossings.Directional.LensProfile31
import GrossCrossings.Directional.LensProj31
import GrossCrossings.Directional.LensRates31
import GrossCrossings.Directional.LensRect31
import GrossCrossings.Directional.LensSeries31
import GrossCrossings.Directional.LensSeriesMax31
import GrossCrossings.Directional.LensShift31
import GrossCrossings.Directional.LensShort31
import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensSpread31
import GrossCrossings.Directional.LensStair31
import GrossCrossings.Directional.LensStairSize31
import GrossCrossings.Directional.LensStep31
import GrossCrossings.Directional.LensStraighten31
import GrossCrossings.Directional.LensSubdivision31
import GrossCrossings.Directional.LensTower31
import GrossCrossings.Directional.LensTransfer31
import GrossCrossings.Directional.LensTransport31
import GrossCrossings.Directional.LensTree31
import GrossCrossings.Directional.LensVanish31
import GrossCrossings.Directional.LensWeak31
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAdams31,
                `GrossCrossings.Directional.LensAdjust31,
                `GrossCrossings.Directional.LensApprox31,
                `GrossCrossings.Directional.LensAverage31,
                `GrossCrossings.Directional.LensAvoid31,
                `GrossCrossings.Directional.LensBase31,
                `GrossCrossings.Directional.LensBlock31,
                `GrossCrossings.Directional.LensCarry31,
                `GrossCrossings.Directional.LensCharts31,
                `GrossCrossings.Directional.LensClass31,
                `GrossCrossings.Directional.LensCoef31,
                `GrossCrossings.Directional.LensComparison31,
                `GrossCrossings.Directional.LensData31,
                `GrossCrossings.Directional.LensDenom31,
                `GrossCrossings.Directional.LensDiffPlan31,
                `GrossCrossings.Directional.LensExpand31,
                `GrossCrossings.Directional.LensFrame31,
                `GrossCrossings.Directional.LensFrequent31,
                `GrossCrossings.Directional.LensFrob31,
                `GrossCrossings.Directional.LensGrowth31,
                `GrossCrossings.Directional.LensHomotopy31,
                `GrossCrossings.Directional.LensJump31,
                `GrossCrossings.Directional.LensLogMove31,
                `GrossCrossings.Directional.LensNil31,
                `GrossCrossings.Directional.LensNorm31,
                `GrossCrossings.Directional.LensNull31,
                `GrossCrossings.Directional.LensPaths31,
                `GrossCrossings.Directional.LensPeak31,
                `GrossCrossings.Directional.LensPlan31,
                `GrossCrossings.Directional.LensPrime31,
                `GrossCrossings.Directional.LensProfile31,
                `GrossCrossings.Directional.LensProj31,
                `GrossCrossings.Directional.LensRates31,
                `GrossCrossings.Directional.LensRect31,
                `GrossCrossings.Directional.LensSeries31,
                `GrossCrossings.Directional.LensSeriesMax31,
                `GrossCrossings.Directional.LensShift31,
                `GrossCrossings.Directional.LensShort31,
                `GrossCrossings.Directional.LensSphere31,
                `GrossCrossings.Directional.LensSpread31,
                `GrossCrossings.Directional.LensStair31,
                `GrossCrossings.Directional.LensStairSize31,
                `GrossCrossings.Directional.LensStep31,
                `GrossCrossings.Directional.LensStraighten31,
                `GrossCrossings.Directional.LensSubdivision31,
                `GrossCrossings.Directional.LensTower31,
                `GrossCrossings.Directional.LensTransfer31,
                `GrossCrossings.Directional.LensTransport31,
                `GrossCrossings.Directional.LensTree31,
                `GrossCrossings.Directional.LensVanish31,
                `GrossCrossings.Directional.LensWeak31]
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

#print axioms GrossCrossings.Directional.LensDiffPlan31.from_difference
#print axioms GrossCrossings.Directional.LensProfile31.profile
#print axioms GrossCrossings.Directional.LensJump31.gap
#print axioms GrossCrossings.Directional.LensJump31.flat_and_unbounded
#print axioms GrossCrossings.Directional.LensStep31.step
#print axioms GrossCrossings.Directional.LensRect31.comparison_iff_den_max
#print axioms GrossCrossings.Directional.LensClass31.endpoint_iff
