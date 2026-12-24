import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Identifying the law from continuous test functions

The source measure can be the unnormalized volume of a ball.
The statement also covers measures of mass zero.
-/

open MeasureTheory ProbabilityTheory Set

namespace GrossCrossings.Directional.WindowBetaLaw

/-- Continuous tests identify the pushforward even before the source is normalized. -/
theorem map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {a b : ℝ} (hf : Measurable f) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ g : ℝ → ℝ, Continuous g →
      (∫ x, g (f x) ∂μ) = μ.real univ * ∫ y, g y ∂betaMeasure a b) :
    μ.map f = μ univ • betaMeasure a b := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hone : betaMeasure a b univ = 1 := measure_univ
  have : IsFiniteMeasure (μ univ • betaMeasure a b) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, hone, smul_eq_mul, mul_one]
    exact measure_lt_top _ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul]
  exact h g g.continuous

end GrossCrossings.Directional.WindowBetaLaw
