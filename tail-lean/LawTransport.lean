import LawIdentification

/-!
# One weak limit for equivalent ordered-pair cutoffs

Changing the statistic at finitely many primes can affect infinitely many
empirical measures. We transfer convergence by bounding the effect of those
primes on averages. For a prescribed rational algebra only the isomorphism
condition on the rational spans of the trace-basis models is required.
-/

noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open GrossCrossings.GrossModel GrossCrossings.Directional
open GrossCrossings.Directional.GrossBridge GrossCrossings.Directional.Tail

/-- A finite exceptional set among primes preserves the weak limit. -/
theorem primeLaw_congr {z w : ℕ → ℝ}
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → z p = w p)
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw w) atTop (𝓝 μ)) :
    Tendsto (primeLaw z) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hwf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hf : ∀ᶠ p : ℕ in atTop, p.Prime → |(f ∘ z) p - (f ∘ w) p| ≤ ε / 4 := by
    filter_upwards [he] with p hp
    intro hprime
    simp only [Function.comp_apply, hp hprime, sub_self, abs_zero]
    exact hδ.le
  filter_upwards [primeAverage_close hδ hf, Metric.tendsto_nhds.mp hwf _ (half_pos hε),
    eventually_ge_atTop 2] with X hx hy hX
  refine (dist_triangle _ (∫ y, f y ∂(primeLaw w X : Measure ℝ)) _).trans_lt ?_
  have hdist : dist (∫ y, f y ∂(primeLaw z X : Measure ℝ))
      (∫ y, f y ∂(primeLaw w X : Measure ℝ)) < ε/2 := by
    rw [primeLaw_integral z hX f f.continuous, primeLaw_integral w hX f f.continuous]
    exact hx.trans_eq (by ring)
  exact (add_lt_add hdist hy).trans_eq (add_halves ε)

theorem law_of_eventual {z : ℕ → ℝ}
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → z p = statistic p)
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ)) :
    Tendsto (primeLaw z) atTop (𝓝 μ) :=
  primeLaw_congr he hw

theorem type_weak_of_gross {μ : ProbabilityMeasure ℝ}
    (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ)) :
    Tendsto (primeLaw (primeRatio typeMaximum)) atTop (𝓝 μ) := by
  refine law_of_eventual ?_ hw
  exact Eventually.of_forall fun p hp => by
    rw [statistic, primeRatio, primeRatio, type_eq_gross hp.pos]

theorem maximal_weak_of_gross (A : ℕ → Subalgebra ℚ H)
    (hc : ∀ᶠ p in throughPrimes, RationalClass p (A p))
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ)) :
    Tendsto (primeLaw (primeRatio (fun p => maximalMaximum (A p)))) atTop (𝓝 μ) := by
  have hm := maximal_eventually A hc
  rw [throughPrimes, eventually_inf_principal] at hm
  refine law_of_eventual ?_ hw
  filter_upwards [hm] with p hp
  intro hprime
  rw [statistic, primeRatio, primeRatio, hp hprime, gross_eq_matrix hprime.pos]

/-- The cutoff defined using conjugacy of Hamilton subrings has the
unconditional residue-fraction law. -/
theorem type_law :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw (primeRatio typeMaximum)) atTop (𝓝 μ) ∧
      ∀ x : ℝ, 0 < x → (μ : Measure ℝ).real (Iic (slope x)) = rowFraction x := by
  obtain ⟨μ,hμ,hcdf⟩ := gross_law
  exact ⟨μ,type_weak_of_gross hμ,hcdf⟩

/-- The cutoff over pairs of nonconjugate maximal orders in a prescribed
family of rational algebras has this law under the indicated classification
condition at all sufficiently large primes. -/
theorem maximal_law (A : ℕ → Subalgebra ℚ H)
    (hc : ∀ᶠ p in throughPrimes, RationalClass p (A p)) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (primeLaw (primeRatio (fun p => maximalMaximum (A p)))) atTop (𝓝 μ) ∧
      ∀ x : ℝ, 0 < x → (μ : Measure ℝ).real (Iic (slope x)) = rowFraction x := by
  obtain ⟨μ,hμ,hcdf⟩ := gross_law
  exact ⟨μ,maximal_weak_of_gross A hc hμ,hcdf⟩

end LowerLaw
end

#print axioms LowerLaw.primeLaw_congr
#print axioms LowerLaw.law_of_eventual
#print axioms LowerLaw.type_weak_of_gross
#print axioms LowerLaw.maximal_weak_of_gross
#print axioms LowerLaw.type_law
#print axioms LowerLaw.maximal_law
