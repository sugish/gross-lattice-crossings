import GrossCrossings.Directional.ThreeTripleBox
import GrossCrossings.Directional.ThreeMarkContinuity

/-!
# Fixed conditional limits for the two marked triples

Weak convergence is on the original sample space. The limiting law of
each triple is supplied through the powered conditional CDF alone. In
particular the box faces need no additional null-set assumption. A single
almost-everywhere continuity hypothesis on the mark suffices for both cuts.
-/

namespace GrossCrossings.Directional.ThreeConditionalTransfer

open MeasureTheory ProbabilityTheory Set Filter Topology
  ThreeMarkContinuity ThreePoweredBox ThreeConditionalPortmanteau

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω} {L : Filter ι}
    {s t U : Ω → ℝ} {B : ℝ}

/-- Condition on the product of the first length and the square of the
second. No regularity of the mark outside this region is required beyond
measurability. -/
theorem product (h : Tendsto μs L (𝓝 μ)) (hs : Continuous s) (ht : Continuous t)
    (ht0 : ∀ ω, 0 < t ω) (hm : Measurable U)
    (hu : ∀ᵐ ω ∂(μ : Measure Ω), s ω * t ω ^ 2 ≤ 1 → ContinuousAt U ω)
    (heq : (μ : Measure Ω) {ω | s ω * t ω ^ 2 = 1} = 0)
    (hlaw : ∀ X ∈ Icc (0 : ℝ) 1, ∀ Y ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      ((μ : Measure Ω)[|{ω | s ω * t ω ^ 2 ≤ 1}]).real
        (closedBox (fun ω => (s ω / t ω) ^ 2) (fun ω => (s ω * t ω ^ 2) ^ 2) U X Y c)
        = X * Y * c)
    (b : Fin 3 → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real {ω | s ω * t ω ^ 2 ≤ 1}) ∧
      Tendsto (fun i => conditional (μs i) {ω | s ω * t ω ^ 2 ≤ 1}
        (box (productCoords s t U) (fun _ => 0) b)) L (𝓝 (∏ j, b j)) := by
  have hD := (product_closed hs ht).measurableSet
  refine ThreeConditionalLower.product_cdf (f := productCoords s t U) h
    (measure_mono_null (product_frontier hs ht) heq)
    (ThreeTripleBox.mass_pos hD hlaw) hD ?_ ?_ (ThreeTripleBox.lowerLaw hD hlaw) b hb
  · intro j
    fin_cases j
    · exact ((hs.div₀ ht (fun ω => (ht0 ω).ne')).pow 2).measurable
    · exact ((hs.mul (ht.pow 2)).pow 2).measurable
    · exact hm
  · intro j
    filter_upwards [hu] with ω hω hi
    have hcut : ω ∈ {v | s v * t v ^ 2 ≤ 1} := interior_subset hi
    exact product_at_point hs.continuousAt ht.continuousAt (ht0 ω) (hω hcut) j

/-- For a second-length cut at most one, the product cut contains
the whole conditioning event. -/
theorem second (h : Tendsto μs L (𝓝 μ)) (hs : Continuous s) (ht : Continuous t)
    (ht0 : ∀ ω, 0 < t ω) (hm : Measurable U)
    (hu : ∀ᵐ ω ∂(μ : Measure Ω), s ω * t ω ^ 2 ≤ 1 → ContinuousAt U ω)
    (hB : B ∈ Ioc 0 1) (hst : ∀ ω, s ω ≤ t ω)
    (heq : (μ : Measure Ω) {ω | t ω = B} = 0)
    (hlaw : ∀ X ∈ Icc (0 : ℝ) 1, ∀ Y ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      ((μ : Measure Ω)[|{ω | t ω ≤ B}]).real
        (closedBox (fun ω => (s ω / t ω) ^ 4) (fun ω => (t ω / B) ^ 6) U X Y c)
        = X * Y * c)
    (b : Fin 3 → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real {ω | t ω ≤ B}) ∧
      Tendsto (fun i => conditional (μs i) {ω | t ω ≤ B}
        (box (secondCoords s t U B) (fun _ => 0) b)) L (𝓝 (∏ j, b j)) := by
  have hD := (second_closed ht B).measurableSet
  refine ThreeConditionalLower.product_cdf (f := secondCoords s t U B) h
    (measure_mono_null (second_frontier ht B) heq)
    (ThreeTripleBox.mass_pos hD hlaw) hD ?_ ?_ (ThreeTripleBox.lowerLaw hD hlaw) b hb
  · intro j
    fin_cases j
    · exact ((hs.div₀ ht (fun ω => (ht0 ω).ne')).pow 4).measurable
    · exact ((ht.div_const B).pow 6).measurable
    · exact hm
  · intro j
    filter_upwards [hu] with ω hω hi
    have hmem : ω ∈ {v | t v ≤ B} := interior_subset hi
    have hcut : t ω ≤ B := hmem
    have hone := hcut.trans hB.2
    have hprod : s ω * t ω ^ 2 ≤ 1 :=
      (mul_le_of_le_one_left (sq_nonneg _) ((hst ω).trans hone)).trans
        (pow_le_one₀ (ht0 ω).le hone)
    exact second_at_point hs.continuousAt ht.continuousAt (ht0 ω) hB.1 (hω hprod) j

end

end GrossCrossings.Directional.ThreeConditionalTransfer
