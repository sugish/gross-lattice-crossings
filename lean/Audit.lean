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
                ``GrossCrossings.LocalClassification.all_places] do
    let deps ← collectAxioms decl
    let unexpected := deps.filter fun n => !permitted.contains n
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms: {unexpected}"
    logInfo m!"{decl}: {deps}"
