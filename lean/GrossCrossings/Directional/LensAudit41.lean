import GrossCrossings.Directional.LensAdjacent41
import GrossCrossings.Directional.LensAdjacentDim41
import GrossCrossings.Directional.LensAdjacentGen41
import GrossCrossings.Directional.LensDiagonal41
import GrossCrossings.Directional.LensExchange41
import GrossCrossings.Directional.LensExchangeCount41
import GrossCrossings.Directional.LensFaceBudget41
import GrossCrossings.Directional.LensFaceRoutes41
import GrossCrossings.Directional.LensIntervals41
import GrossCrossings.Directional.LensJoinAction41
import GrossCrossings.Directional.LensJoinAudit41
import GrossCrossings.Directional.LensJoinBand41
import GrossCrossings.Directional.LensJoinBottom41
import GrossCrossings.Directional.LensJoinClosed41
import GrossCrossings.Directional.LensJoinCount41
import GrossCrossings.Directional.LensJoinCut41
import GrossCrossings.Directional.LensJoinDim41
import GrossCrossings.Directional.LensJoinExtend41
import GrossCrossings.Directional.LensJoinModel41
import GrossCrossings.Directional.LensJoinNorth41
import GrossCrossings.Directional.LensJoinPaths41
import GrossCrossings.Directional.LensJoinPole41
import GrossCrossings.Directional.LensJoinProject41
import GrossCrossings.Directional.LensJoinRealize41
import GrossCrossings.Directional.LensJoinScale41
import GrossCrossings.Directional.LensJoinSublevel41
import GrossCrossings.Directional.LensJoinSupport41
import GrossCrossings.Directional.LensJoinSwap41
import GrossCrossings.Directional.LensLayout41
import GrossCrossings.Directional.LensMargin41
import GrossCrossings.Directional.LensProject41
import GrossCrossings.Directional.LensRoute41
import GrossCrossings.Directional.LensRouteAll41
import GrossCrossings.Directional.LensScores41
import GrossCrossings.Directional.LensSpherical41
import GrossCrossings.Directional.LensTies41
import GrossCrossings.Directional.LensTwoRoute41
import GrossCrossings.Directional.LensWeightJoin41
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAdjacent41,
                `GrossCrossings.Directional.LensAdjacentDim41,
                `GrossCrossings.Directional.LensAdjacentGen41,
                `GrossCrossings.Directional.LensDiagonal41,
                `GrossCrossings.Directional.LensExchange41,
                `GrossCrossings.Directional.LensExchangeCount41,
                `GrossCrossings.Directional.LensFaceBudget41,
                `GrossCrossings.Directional.LensFaceRoutes41,
                `GrossCrossings.Directional.LensIntervals41,
                `GrossCrossings.Directional.LensJoinAction41,
                `GrossCrossings.Directional.LensJoinAudit41,
                `GrossCrossings.Directional.LensJoinBand41,
                `GrossCrossings.Directional.LensJoinBottom41,
                `GrossCrossings.Directional.LensJoinClosed41,
                `GrossCrossings.Directional.LensJoinCount41,
                `GrossCrossings.Directional.LensJoinCut41,
                `GrossCrossings.Directional.LensJoinDim41,
                `GrossCrossings.Directional.LensJoinExtend41,
                `GrossCrossings.Directional.LensJoinModel41,
                `GrossCrossings.Directional.LensJoinNorth41,
                `GrossCrossings.Directional.LensJoinPaths41,
                `GrossCrossings.Directional.LensJoinPole41,
                `GrossCrossings.Directional.LensJoinProject41,
                `GrossCrossings.Directional.LensJoinRealize41,
                `GrossCrossings.Directional.LensJoinScale41,
                `GrossCrossings.Directional.LensJoinSublevel41,
                `GrossCrossings.Directional.LensJoinSupport41,
                `GrossCrossings.Directional.LensJoinSwap41,
                `GrossCrossings.Directional.LensLayout41,
                `GrossCrossings.Directional.LensMargin41,
                `GrossCrossings.Directional.LensProject41,
                `GrossCrossings.Directional.LensRoute41,
                `GrossCrossings.Directional.LensRouteAll41,
                `GrossCrossings.Directional.LensScores41,
                `GrossCrossings.Directional.LensSpherical41,
                `GrossCrossings.Directional.LensTies41,
                `GrossCrossings.Directional.LensTwoRoute41,
                `GrossCrossings.Directional.LensWeightJoin41]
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

#print axioms GrossCrossings.Directional.LensSpherical41.seed_dim
#print axioms GrossCrossings.Directional.LensFaceBudget41.budget
#print axioms GrossCrossings.Directional.LensFaceRoutes41.permutable
#print axioms GrossCrossings.Directional.LensJoinPole41.pole
#print axioms GrossCrossings.Directional.LensJoinRealize41.onFaces
#print axioms GrossCrossings.Directional.LensJoinAudit41.unbounded_nat
