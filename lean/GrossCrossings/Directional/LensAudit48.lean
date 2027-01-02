import GrossCrossings.Directional.LensPrimary46
import GrossCrossings.Directional.LensPrimary46Layer
import GrossCrossings.Directional.LensPrimary46Lists
import GrossCrossings.Directional.LensPrimary46Match
import GrossCrossings.Directional.LensPrimary46Path
import GrossCrossings.Directional.LensPrimary46Phases
import GrossCrossings.Directional.LensPrimary46Piece
import GrossCrossings.Directional.LensPrimary46Pole
import GrossCrossings.Directional.LensPrimary46Pure
import GrossCrossings.Directional.LensPrimary46Select
import GrossCrossings.Directional.LensPrimary46Separate
import GrossCrossings.Directional.LensPrimary46Split
import GrossCrossings.Directional.LensRay46
import GrossCrossings.Directional.LensRay46Avoid
import GrossCrossings.Directional.LensRay46Frame
import GrossCrossings.Directional.LensRay46Generic
import GrossCrossings.Directional.LensRay46Growth
import GrossCrossings.Directional.LensRay46Indep
import GrossCrossings.Directional.LensRay46Labels
import GrossCrossings.Directional.LensRay46Scalar
import Lean.Util.CollectAxioms

/-! Fail on an unexpected axiom in any of the proof modules. -/
open Lean Elab Command
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mods := #[`GrossCrossings.Directional.LensPrimary46,
                `GrossCrossings.Directional.LensPrimary46Layer,
                `GrossCrossings.Directional.LensPrimary46Lists,
                `GrossCrossings.Directional.LensPrimary46Match,
                `GrossCrossings.Directional.LensPrimary46Path,
                `GrossCrossings.Directional.LensPrimary46Phases,
                `GrossCrossings.Directional.LensPrimary46Piece,
                `GrossCrossings.Directional.LensPrimary46Pole,
                `GrossCrossings.Directional.LensPrimary46Pure,
                `GrossCrossings.Directional.LensPrimary46Select,
                `GrossCrossings.Directional.LensPrimary46Separate,
                `GrossCrossings.Directional.LensPrimary46Split,
                `GrossCrossings.Directional.LensRay46,
                `GrossCrossings.Directional.LensRay46Avoid,
                `GrossCrossings.Directional.LensRay46Frame,
                `GrossCrossings.Directional.LensRay46Generic,
                `GrossCrossings.Directional.LensRay46Growth,
                `GrossCrossings.Directional.LensRay46Indep,
                `GrossCrossings.Directional.LensRay46Labels,
                `GrossCrossings.Directional.LensRay46Scalar]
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

#print axioms GrossCrossings.Directional.LensPrimary46.comparisons
#print axioms GrossCrossings.Directional.LensPrimary46.onFaces
#print axioms GrossCrossings.Directional.LensPrimary46.unbounded
#print axioms GrossCrossings.Directional.LensRay46Growth.signed_lower
#print axioms GrossCrossings.Directional.LensRay46Growth.slope
#print axioms GrossCrossings.Directional.LensRay46Growth.diverges
