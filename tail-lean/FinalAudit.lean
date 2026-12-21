import PrimeWindows
import Lean.Util.CollectAxioms

/-!
# Audit of the results and their actual types
ExplicitInput.PublishedBound and Lemma4 are propositions used as arguments.
An axiom check alone does not prove a proposition occurring as an argument.
-/
#print Survival.Many
#print ZeroCountBridge.surviving
#print ResidueCount.b
#print WindowCore.both
#print SignalSigns.R
#print TailObservable.Y
#print TailObservable.E
#print ExplicitInput.PublishedBound
#print ExplicitInput.Lemma4
#print GrossFrequency.conclusion

#check VerifiedZeros.bins
#check VerifiedZeros.counts
#check Conductor24.logSum_neg
#check Multiplicity24.identity
#check ResidueCount.fibre
#check VerifiedZeros.many
#check VerifiedZeros.high
#check VerifiedZeros.infinite
#check VerifiedZeros.exact_theta
#check Central24.L_nonzero
#check OrderSymmetry.symm
#check GrossConclusion.square_sum
#check VerifiedZeros.zeros_both
#check GrossConclusion.zeros_quantitative
#check PrimeTransfer.transfer
#check PrimeTransfer.observable
#check ExplicitInput.mem_zeros
#check ExplicitInput.term_L
#check ExplicitInput.align
#check ExplicitInput.ave_main
#check ExplicitInput.strict_of_inclusive
#check ExplicitInput.approximation
#check Quantitative.ordinary
#check Quantitative.two_signs
#check GrossConclusion.prime_windows
#check GrossConclusion.count_both

#print PI.ExplicitFormulaWith
#print FromPI.Matched
#print FromPI.negligible
#check explicitFormula_closed
#check FromPI.imprimitive
#check FromPI.ends
#check FromPI.align
#check FromPI.main_error
#check FromPI.matched_of
#check PrimeWindows.matched
#check PrimeWindows.weighted
#check PrimeWindows.strict_counts
#check PrimeWindows.approximation
#check PrimeWindows.quantitative
#check PrimeWindows.witness
#check PrimeWindows.both

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``VerifiedZeros.bins,
                ``VerifiedZeros.counts,
                ``Conductor24.logSum_neg,
                ``Multiplicity24.identity,
                ``ResidueCount.fibre,
                ``VerifiedZeros.many,
                ``VerifiedZeros.high,
                ``VerifiedZeros.infinite,
                ``VerifiedZeros.exact_theta,
                ``Central24.L_nonzero,
                ``OrderSymmetry.symm,
                ``GrossConclusion.square_sum,
                ``VerifiedZeros.zeros_both,
                ``GrossConclusion.zeros_quantitative,
                ``PrimeTransfer.transfer,
                ``PrimeTransfer.observable,
                ``ExplicitInput.mem_zeros,
                ``ExplicitInput.term_L,
                ``ExplicitInput.align,
                ``ExplicitInput.ave_main,
                ``ExplicitInput.strict_of_inclusive,
                ``ExplicitInput.approximation,
                ``Quantitative.ordinary,
                ``Quantitative.two_signs,
                ``GrossConclusion.prime_windows,
                ``GrossConclusion.count_both,
                ``explicitFormula_closed,
                ``FromPI.imprimitive,
                ``FromPI.ends,
                ``FromPI.align,
                ``FromPI.main_error,
                ``FromPI.matched_of,
                ``PrimeWindows.matched,
                ``PrimeWindows.weighted,
                ``PrimeWindows.strict_counts,
                ``PrimeWindows.approximation,
                ``PrimeWindows.quantitative,
                ``PrimeWindows.witness,
                ``PrimeWindows.both] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} verified with {deps}"
