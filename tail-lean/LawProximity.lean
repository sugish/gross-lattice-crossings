import LawTransport

/-!
# Transport of the weak law under a vanishing discrepancy

The discrepancy is required to vanish only along the primes. No bound
on either sequence away from the primes is needed.
-/

noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory

/-- Asymptotically equal statistics over the primes share weak limits,
including limits with atoms. -/
theorem primeLaw_of_proximity {z w : ℕ → ℝ}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → |z p - w p| ≤ ε)
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw w) atTop (𝓝 μ)) :
    Tendsto (primeLaw z) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hb ⟨L,hL⟩
  have hwf := tendsto_iff_forall_lipschitz_integral_tendsto.mp hw f hb ⟨L,hL⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  have hf : ∀ᶠ p : ℕ in atTop, p.Prime → |(f ∘ z) p - (f ∘ w) p| ≤ ε / 4 := by
    filter_upwards [he _ (div_pos hδ hpos)] with p hp
    intro hprime
    rw [Function.comp_apply, Function.comp_apply, ← Real.dist_eq]
    apply (hL.dist_le_mul _ _).trans
    rw [Real.dist_eq]
    calc
      _ ≤ ((L : ℝ)+1) * |z p - w p| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ hpos).mp (hp hprime)
  filter_upwards [primeAverage_close hδ hf, Metric.tendsto_nhds.mp hwf _ (half_pos hε),
    eventually_ge_atTop 2] with X hx hy hX
  refine (dist_triangle _ (∫ y, f y ∂(primeLaw w X : Measure ℝ)) _).trans_lt ?_
  have hdist : dist (∫ y, f y ∂(primeLaw z X : Measure ℝ))
      (∫ y, f y ∂(primeLaw w X : Measure ℝ)) < ε/2 := by
    rw [primeLaw_integral z hX f hL.continuous, primeLaw_integral w hX f hL.continuous]
    exact hx.trans_eq (by ring)
  exact (add_lt_add hdist hy).trans_eq (add_halves ε)

/-- Application to the intrinsic Gross statistic. -/
theorem law_of_proximity {z : ℕ → ℝ}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → |z p - statistic p| ≤ ε)
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw statistic) atTop (𝓝 μ)) :
    Tendsto (primeLaw z) atTop (𝓝 μ) :=
  primeLaw_of_proximity he hw

end LowerLaw
end

#print axioms LowerLaw.primeLaw_of_proximity
#print axioms LowerLaw.law_of_proximity
