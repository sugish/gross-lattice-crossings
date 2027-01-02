import GrossCrossings.Directional.LensCartan47
import GrossCrossings.Directional.LensCartan47Digits
import GrossCrossings.Directional.LensCluster46Asymptotics
import GrossCrossings.Directional.LensCluster46CLT
import GrossCrossings.Directional.LensCluster46Digit
import GrossCrossings.Directional.LensCluster46Error
import GrossCrossings.Directional.LensCluster46Fourier
import GrossCrossings.Directional.LensContradiction47
import GrossCrossings.Directional.LensDirect46Bridge
import GrossCrossings.Directional.LensDirect46Cancel
import GrossCrossings.Directional.LensDirect46Carry
import GrossCrossings.Directional.LensDirect46Central
import GrossCrossings.Directional.LensDirect46Compare
import GrossCrossings.Directional.LensDirect46Exact
import GrossCrossings.Directional.LensDirect46Vanish
import GrossCrossings.Directional.LensDual46
import GrossCrossings.Directional.LensDual46Basis
import GrossCrossings.Directional.LensDual46Local
import GrossCrossings.Directional.LensDual46Power
import GrossCrossings.Directional.LensDual46Reverse
import GrossCrossings.Directional.LensDual46Span
import GrossCrossings.Directional.LensLucas47
import GrossCrossings.Directional.LensObstruction47
import GrossCrossings.Directional.LensPeriod47
import GrossCrossings.Directional.LensPower49
import GrossCrossings.Directional.LensSteenrod46
import GrossCrossings.Directional.LensTail46
import GrossCrossings.Directional.LensTwoCarries47
import GrossCrossings.Directional.LensTwoCarriesGeneral47
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensCartan47,
                `GrossCrossings.Directional.LensCartan47Digits,
                `GrossCrossings.Directional.LensCluster46Asymptotics,
                `GrossCrossings.Directional.LensCluster46CLT,
                `GrossCrossings.Directional.LensCluster46Digit,
                `GrossCrossings.Directional.LensCluster46Error,
                `GrossCrossings.Directional.LensCluster46Fourier,
                `GrossCrossings.Directional.LensContradiction47,
                `GrossCrossings.Directional.LensDirect46Bridge,
                `GrossCrossings.Directional.LensDirect46Cancel,
                `GrossCrossings.Directional.LensDirect46Carry,
                `GrossCrossings.Directional.LensDirect46Central,
                `GrossCrossings.Directional.LensDirect46Compare,
                `GrossCrossings.Directional.LensDirect46Exact,
                `GrossCrossings.Directional.LensDirect46Vanish,
                `GrossCrossings.Directional.LensDual46,
                `GrossCrossings.Directional.LensDual46Basis,
                `GrossCrossings.Directional.LensDual46Local,
                `GrossCrossings.Directional.LensDual46Power,
                `GrossCrossings.Directional.LensDual46Reverse,
                `GrossCrossings.Directional.LensDual46Span,
                `GrossCrossings.Directional.LensLucas47,
                `GrossCrossings.Directional.LensObstruction47,
                `GrossCrossings.Directional.LensPeriod47,
                `GrossCrossings.Directional.LensPower49,
                `GrossCrossings.Directional.LensSteenrod46,
                `GrossCrossings.Directional.LensTail46,
                `GrossCrossings.Directional.LensTwoCarries47,
                `GrossCrossings.Directional.LensTwoCarriesGeneral47]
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

#print axioms GrossCrossings.Directional.LensCluster46.arithmetic_clt
#print axioms GrossCrossings.Directional.LensDual46.local_span_iff
#print axioms GrossCrossings.Directional.LensDual46.power_last
#print axioms GrossCrossings.Directional.LensDirect46.last_nonzero_local
#print axioms GrossCrossings.Directional.LensDirect46.exact_at_log
#print axioms GrossCrossings.Directional.LensPower49.power_eq
#print axioms GrossCrossings.Directional.LensSteenrod46.impossible
#print axioms GrossCrossings.Directional.LensContradiction47.cube
#print axioms GrossCrossings.Directional.LensObstruction47.pair
#print axioms GrossCrossings.Directional.LensObstruction47.power
