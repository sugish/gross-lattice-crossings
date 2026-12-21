import Intrinsic
import Lean.Util.CollectAxioms

open Lean Elab Command
open GrossCrossings.Directional.GrossBridge

run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``same_ramification, ``global_symbol_uniqueness, ``prescribed_equiv,
      ``prescribed_class, ``prescribed_maximum, ``prescribed_eventually, ``prescribed_limits,
      ``exists_pure_pair, ``rescale_pure, ``central_presentation,
      ``intrinsic_ramified, ``intrinsic_maximum, ``intrinsic_limits] do
    let found ← collectAxioms name
    unless found.all allowed.contains do
      throwError "{name}: {found}"
    logInfo m!"{name}: {found}"

#print axioms GrossCrossings.Directional.GrossBridge.intrinsic_limits
#check GrossCrossings.Directional.GrossBridge.intrinsic_limits
