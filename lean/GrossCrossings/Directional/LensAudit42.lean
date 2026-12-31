import GrossCrossings.Directional.LensAverage42
import GrossCrossings.Directional.LensBPTest42
import GrossCrossings.Directional.LensClock42
import GrossCrossings.Directional.LensClockOrbit42
import GrossCrossings.Directional.LensCofinal42
import GrossCrossings.Directional.LensDelay42
import GrossCrossings.Directional.LensFactorLift42
import GrossCrossings.Directional.LensFactorRaise42
import GrossCrossings.Directional.LensFramed42
import GrossCrossings.Directional.LensFramePaste42
import GrossCrossings.Directional.LensHomotopy42
import GrossCrossings.Directional.LensJoinLift42
import GrossCrossings.Directional.LensJoinRaise42
import GrossCrossings.Directional.LensRadial42
import GrossCrossings.Directional.LensRadialFrame42
import GrossCrossings.Directional.LensShiftClass42
import GrossCrossings.Directional.LensShiftMean42
import GrossCrossings.Directional.LensShiftPrime42
import GrossCrossings.Directional.LensSylowCount42
import GrossCrossings.Directional.LensSylowPeriod42
import GrossCrossings.Directional.LensSylowTail42
import GrossCrossings.Directional.LensTailMean42
import GrossCrossings.Directional.LensUnion42
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensAverage42,
                `GrossCrossings.Directional.LensBPTest42,
                `GrossCrossings.Directional.LensClock42,
                `GrossCrossings.Directional.LensClockOrbit42,
                `GrossCrossings.Directional.LensCofinal42,
                `GrossCrossings.Directional.LensDelay42,
                `GrossCrossings.Directional.LensFactorLift42,
                `GrossCrossings.Directional.LensFactorRaise42,
                `GrossCrossings.Directional.LensFramed42,
                `GrossCrossings.Directional.LensFramePaste42,
                `GrossCrossings.Directional.LensHomotopy42,
                `GrossCrossings.Directional.LensJoinLift42,
                `GrossCrossings.Directional.LensJoinRaise42,
                `GrossCrossings.Directional.LensRadial42,
                `GrossCrossings.Directional.LensRadialFrame42,
                `GrossCrossings.Directional.LensShiftClass42,
                `GrossCrossings.Directional.LensShiftMean42,
                `GrossCrossings.Directional.LensShiftPrime42,
                `GrossCrossings.Directional.LensSylowCount42,
                `GrossCrossings.Directional.LensSylowPeriod42,
                `GrossCrossings.Directional.LensSylowTail42,
                `GrossCrossings.Directional.LensTailMean42,
                `GrossCrossings.Directional.LensUnion42]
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

#print axioms GrossCrossings.Directional.LensCofinal42.jump
#print axioms GrossCrossings.Directional.LensCofinal42.unbounded_nat
#print axioms GrossCrossings.Directional.LensFramed42.transport
#print axioms GrossCrossings.Directional.LensHomotopy42.extend
#print axioms GrossCrossings.Directional.LensFactorRaise42.raise
#print axioms GrossCrossings.Directional.LensJoinRaise42.raise_iff
#print axioms GrossCrossings.Directional.LensSylow39.bounded_iff
#print axioms GrossCrossings.Directional.LensBPTest42.milnor_limit
