import LawRamified
import Lean.Util.CollectAxioms

#print GrossCrossings.Directional.GrossBridge.RamifiedModel
#print GrossCrossings.Directional.GrossBridge.ExactMaximum
#print GrossCrossings.Directional.GrossBridge.MaximalCovers
#print GrossCrossings.Directional.GrossBridge.maximalMaximum
#print GrossCrossings.Directional.GrossBridge.spanCutoffs
#print GrossCrossings.Directional.GrossBridge.bestAlgebra

#check GrossCrossings.Directional.GrossBridge.best_greatest
#check GrossCrossings.Directional.GrossBridge.span_le_best
#check GrossCrossings.Directional.GrossBridge.best_le_type
#check GrossCrossings.Directional.GrossBridge.best_ramification
#check GrossCrossings.Directional.GrossBridge.common_span_excess
#check GrossCrossings.Directional.GrossBridge.symbol_change
#check GrossCrossings.Directional.GrossBridge.best_close_gross
#check GrossCrossings.Directional.LongAxis.long_span_exceeds
#check GrossCrossings.Directional.LongAxis.norm_rows
#check GrossCrossings.Directional.LongAxis.short_span_ratio_gt
#check GrossCrossings.Directional.LongAxis.near_span
#check LowerLaw.law_of_proximity
#check LowerLaw.best_weak
#check LowerLaw.ramified_law

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``GrossCrossings.Directional.GrossBridge.best_greatest,
                ``GrossCrossings.Directional.GrossBridge.span_le_best,
                ``GrossCrossings.Directional.GrossBridge.best_le_type,
                ``GrossCrossings.Directional.GrossBridge.best_ramification,
                ``GrossCrossings.Directional.GrossBridge.common_span_excess,
                ``GrossCrossings.Directional.GrossBridge.symbol_change,
                ``GrossCrossings.Directional.GrossBridge.best_close_gross,
                ``GrossCrossings.Directional.LongAxis.long_span_exceeds,
                ``GrossCrossings.Directional.LongAxis.norm_rows,
                ``GrossCrossings.Directional.LongAxis.short_span_ratio_gt,
                ``GrossCrossings.Directional.LongAxis.near_span,
                ``LowerLaw.law_of_proximity,
                ``LowerLaw.best_weak,
                ``LowerLaw.ramified_law] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} verified with {deps}"
