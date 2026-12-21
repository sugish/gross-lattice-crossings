import LawResults
import Lean.Util.CollectAxioms

#print GrossCrossings.Directional.GrossBridge.reps
#print GrossCrossings.Directional.GrossBridge.OrderCovers
#print GrossCrossings.Directional.GrossBridge.grossMaximum
#print GrossCrossings.Directional.GrossBridge.TypeCovers
#print GrossCrossings.Directional.GrossBridge.RationalClass
#print GrossCrossings.Directional.primeRatio
#print LowerLaw.statistic
#print LowerLaw.primeLaw
#print GrossCrossings.Directional.Tail.piLT
#print LowerLaw.FiniteRows
#print LowerLaw.latticeError
#print LowerLaw.latticeSignal

#check GrossCrossings.Directional.GrossBridge.gross_eq_matrix
#check GrossCrossings.Directional.GrossBridge.type_eq_gross
#check GrossCrossings.Directional.GrossBridge.gross_all_cuts
#check GrossCrossings.Directional.GrossBridge.gross_row_gap
#check GrossCrossings.Directional.LongAxis.score_square_class
#check GrossCrossings.Directional.LongAxis.rowHit_iff_score
#check LowerLaw.gross_bounds
#check LowerLaw.gross_approx
#check LowerLaw.gross_weak
#check LowerLaw.gross_frequency
#check LowerLaw.gross_law
#check LowerLaw.OrbitData.hcover
#check LowerLaw.OrbitData.hrows
#check LowerLaw.all_scores
#check LowerLaw.finite_rows
#check LowerLaw.row_mass
#check LowerLaw.cut_density
#check LowerLaw.exact_cdf
#check LowerLaw.identified
#check LowerLaw.type_identified
#check LowerLaw.maximal_identified
#check LowerLaw.atoms
#check LowerLaw.signal_eq
#check LowerLaw.oscillation

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``GrossCrossings.Directional.GrossBridge.gross_eq_matrix,
                ``GrossCrossings.Directional.GrossBridge.type_eq_gross,
                ``GrossCrossings.Directional.GrossBridge.gross_all_cuts,
                ``GrossCrossings.Directional.GrossBridge.gross_row_gap,
                ``GrossCrossings.Directional.LongAxis.score_square_class,
                ``GrossCrossings.Directional.LongAxis.rowHit_iff_score,
                ``LowerLaw.gross_bounds,
                ``LowerLaw.gross_approx,
                ``LowerLaw.gross_weak,
                ``LowerLaw.gross_frequency,
                ``LowerLaw.gross_law,
                ``LowerLaw.OrbitData.hcover,
                ``LowerLaw.OrbitData.hrows,
                ``LowerLaw.all_scores,
                ``LowerLaw.finite_rows,
                ``LowerLaw.row_mass,
                ``LowerLaw.cut_density,
                ``LowerLaw.exact_cdf,
                ``LowerLaw.identified,
                ``LowerLaw.type_identified,
                ``LowerLaw.maximal_identified,
                ``LowerLaw.atoms,
                ``LowerLaw.signal_eq,
                ``LowerLaw.oscillation] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} verified with {deps}"
