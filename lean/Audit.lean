import GrossCrossings
import Lean.Util.CollectAxioms

/-! Check transitive logical dependencies, including imported declarations.
Run from this directory with `lake env lean Audit.lean`. -/

open Lean Elab Command

run_cmd
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``GrossCrossings.AllPairsReduction.both_primitive_signs,
                ``GrossCrossings.AllPairsReduction.both_primitive_signs_400,
                ``GrossCrossings.AllPairsReduction.kernelEstimate400_of_lattice_errors,
                ``GrossCrossings.OrderSubring.TraceBasis.three_le_gross_norm,
                ``GrossCrossings.OrderSubring.amplify_subrings,
                ``GrossCrossings.Lemma52.common_abs_on_shell,
                ``GrossCrossings.Lines.unique_coset_representative,
                ``GrossCrossings.Lines.shellCount_eq,
                ``GrossCrossings.Family.first_crossings_at_residue14,
                ``GrossCrossings.Family.first_crossings_at_residue11,
                ``GrossCrossings.Proposition61.proposition_6_1,
                ``GrossCrossings.Proposition61.arbitrarily_large_equal_range,
                ``GrossCrossings.Directional.plane_sign,
                ``GrossCrossings.Directional.extended_sign,
                ``GrossCrossings.Directional.area_polar,
                ``GrossCrossings.Directional.polar_of_sign,
                ``GrossCrossings.Directional.gram_congruent,
                ``GrossCrossings.Directional.plane_bound,
                ``GrossCrossings.Directional.missed_norm,
                ``GrossCrossings.Directional.sharp,
                ``GrossCrossings.Directional.sharp_prime,
                ``GrossCrossings.Directional.binary_shortest,
                ``GrossCrossings.Directional.binary_rigid,
                ``GrossCrossings.Directional.binary_short_basis,
                ``GrossCrossings.Directional.binary_strict,
                ``GrossCrossings.Directional.Glue.completions,
                ``GrossCrossings.Directional.Glue.same_shell,
                ``GrossCrossings.Directional.Glue.inequivalent,
                ``GrossCrossings.Directional.six_common_plane,
                ``GrossCrossings.Directional.six_complete,
                ``GrossCrossings.Directional.six_form_gap,
                ``GrossCrossings.Directional.six_lower,
                ``GrossCrossings.Directional.six_upper,
                ``GrossCrossings.Directional.six_separation,
                ``GrossCrossings.Directional.six_minimum,
                ``GrossCrossings.Directional.six_five_missed,
                ``GrossCrossings.Directional.six_unit_minimum,
                ``GrossCrossings.Directional.six_unit_missed,
                ``GrossCrossings.Directional.sieve_primes,
                ``GrossCrossings.Directional.axis_cluster,
                ``GrossCrossings.Directional.directional_limits,
                ``GrossCrossings.Directional.limits_of_bands,
                ``GrossCrossings.LocalClassification.all_places] do
    let deps ← collectAxioms decl
    let unexpected := deps.filter fun n => !permitted.contains n
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms: {unexpected}"
    logInfo m!"{decl}: {deps}"
