import LawConclusion
import Lean.Util.CollectAxioms

/-!
# Prime density of the explicit residue test
These roots range from the primitive-character estimate to test_density.
The two statements about a separate statistic keep the reduction input.
-/

#print LowerLaw.APUniform
#print LowerLaw.primeDensity
#print LowerLaw.accepted
#print LowerLaw.passes
#print LowerLaw.tableHit
#print LowerLaw.Reduces
#check LowerLaw.all_characters
#check LowerLaw.apDensity_of_uniform
#check LowerLaw.apDensity_union
#check LowerLaw.axes_iff
#check LowerLaw.axis372
#check LowerLaw.build_mul
#check LowerLaw.build13
#check LowerLaw.build17
#check LowerLaw.build23
#check LowerLaw.card_cut
#check LowerLaw.cdf_from_reduction
#check LowerLaw.cdf_of_right_limits
#check LowerLaw.closed_limit
#check LowerLaw.closed_probability
#check LowerLaw.coordinates_good
#check LowerLaw.cut_disjoint
#check LowerLaw.cut_ge
#check LowerLaw.cylinder
#check LowerLaw.cylinder_at
#check LowerLaw.density
#check LowerLaw.density_of_one
#check LowerLaw.density_of_uniform
#check LowerLaw.event_card
#check LowerLaw.factor
#check LowerLaw.factor_dvd
#check LowerLaw.forced
#check LowerLaw.from_reduction
#check LowerLaw.long_to_D
#check LowerLaw.long_to_small
#check LowerLaw.mem_cut
#check LowerLaw.modulus_pos
#check LowerLaw.outcome_card
#check LowerLaw.prime_pi
#check LowerLaw.primeDensity_congr
#check LowerLaw.primeDensity_le
#check LowerLaw.primeLaw_cdf
#check LowerLaw.primitive_change
#check LowerLaw.primitive_change_bound
#check LowerLaw.primitive_limit
#check LowerLaw.prob_of_fibers
#check LowerLaw.pull_prob
#check LowerLaw.pulled_accepted_iff
#check LowerLaw.pulled_iff
#check LowerLaw.root_of_odd_divisor
#check LowerLaw.sample_congr
#check LowerLaw.sample_survive
#check LowerLaw.sample_union
#check LowerLaw.short_to_small
#check LowerLaw.sign_card
#check LowerLaw.sign_true_iff
#check LowerLaw.signs_card
#check LowerLaw.signs_prob
#check LowerLaw.small_iff_cut
#check LowerLaw.small_to_axis
#check LowerLaw.survive_iff_accepted
#check LowerLaw.table_iff
#check LowerLaw.Table.force_core
#check LowerLaw.Table.residual_iff
#check LowerLaw.Table.table_shape
#check LowerLaw.Table.table_size
#check LowerLaw.test_density
#check LowerLaw.uniform
#check LowerLaw.uniform_of_chars
#check LowerLaw.unitCRT_fst
#check LowerLaw.unitCRT_snd
#check LowerLaw.unweight
#check LowerLaw.passes_iff

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``LowerLaw.all_characters,
                ``LowerLaw.apDensity_of_uniform,
                ``LowerLaw.apDensity_union,
                ``LowerLaw.axes_iff,
                ``LowerLaw.axis372,
                ``LowerLaw.build_mul,
                ``LowerLaw.build13,
                ``LowerLaw.build17,
                ``LowerLaw.build23,
                ``LowerLaw.card_cut,
                ``LowerLaw.cdf_from_reduction,
                ``LowerLaw.cdf_of_right_limits,
                ``LowerLaw.closed_limit,
                ``LowerLaw.closed_probability,
                ``LowerLaw.coordinates_good,
                ``LowerLaw.cut_disjoint,
                ``LowerLaw.cut_ge,
                ``LowerLaw.cylinder,
                ``LowerLaw.cylinder_at,
                ``LowerLaw.density,
                ``LowerLaw.density_of_one,
                ``LowerLaw.density_of_uniform,
                ``LowerLaw.event_card,
                ``LowerLaw.factor,
                ``LowerLaw.factor_dvd,
                ``LowerLaw.forced,
                ``LowerLaw.from_reduction,
                ``LowerLaw.long_to_D,
                ``LowerLaw.long_to_small,
                ``LowerLaw.mem_cut,
                ``LowerLaw.modulus_pos,
                ``LowerLaw.outcome_card,
                ``LowerLaw.prime_pi,
                ``LowerLaw.primeDensity_congr,
                ``LowerLaw.primeDensity_le,
                ``LowerLaw.primeLaw_cdf,
                ``LowerLaw.primitive_change,
                ``LowerLaw.primitive_change_bound,
                ``LowerLaw.primitive_limit,
                ``LowerLaw.prob_of_fibers,
                ``LowerLaw.pull_prob,
                ``LowerLaw.pulled_accepted_iff,
                ``LowerLaw.pulled_iff,
                ``LowerLaw.root_of_odd_divisor,
                ``LowerLaw.sample_congr,
                ``LowerLaw.sample_survive,
                ``LowerLaw.sample_union,
                ``LowerLaw.short_to_small,
                ``LowerLaw.sign_card,
                ``LowerLaw.sign_true_iff,
                ``LowerLaw.signs_card,
                ``LowerLaw.signs_prob,
                ``LowerLaw.small_iff_cut,
                ``LowerLaw.small_to_axis,
                ``LowerLaw.survive_iff_accepted,
                ``LowerLaw.table_iff,
                ``LowerLaw.Table.force_core,
                ``LowerLaw.Table.residual_iff,
                ``LowerLaw.Table.table_shape,
                ``LowerLaw.Table.table_size,
                ``LowerLaw.test_density,
                ``LowerLaw.uniform,
                ``LowerLaw.uniform_of_chars,
                ``LowerLaw.unitCRT_fst,
                ``LowerLaw.unitCRT_snd,
                ``LowerLaw.unweight,
                ``LowerLaw.passes_iff] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} verified with {deps}"
