import GrossCrossings.Directional.ThreePoweredBox
import GrossCrossings.Directional.ThreeConditionalPortmanteau

/-!
# Replacing a mark on a null boundary

Conditional laws for the limiting measure use agreement almost everywhere
on the conditioning event. The approximating laws may put mass on the
exceptional closed set. Their conditional discrepancy is controlled by
the mass of that set divided by the mass of the conditioning event.
-/

namespace GrossCrossings.Directional.ThreeMarkReplacement

open MeasureTheory ProbabilityTheory Set Filter Topology ThreePoweredBox
open ThreeConditionalPortmanteau

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {D : Set Ω}

/-- The values of the marks outside the conditioning event are irrelevant. -/
theorem closedBox_congr {μ : Measure Ω} {U V : Ω → ℝ} (hD : MeasurableSet D)
    (he : ∀ᵐ ω ∂μ, ω ∈ D → U ω = V ω) (f g : Ω → ℝ) (X Y c : ℝ) :
    (μ[|D]).real (closedBox f g U X Y c) = (μ[|D]).real (closedBox f g V X Y c) := by
  have h : (D ∩ closedBox f g U X Y c : Set Ω) =ᵐ[μ]
      (D ∩ closedBox f g V X Y c : Set Ω) := by
    filter_upwards [he] with ω hw
    apply propext
    change (ω ∈ D ∧ f ω ∈ Icc 0 X ∧ g ω ∈ Icc 0 Y ∧ U ω ∈ Icc 0 c) ↔
      (ω ∈ D ∧ f ω ∈ Icc 0 X ∧ g ω ∈ Icc 0 Y ∧ V ω ∈ Icc 0 c)
    exact and_congr_right fun hω => by rw [hw hω]
  rw [conditional_real μ hD, conditional_real μ hD, measureReal_congr h]

private theorem compare {ν : ProbabilityMeasure Ω} {N : Set Ω} {U V : Ω → ℝ}
    (he : ∀ᵐ ω ∂(ν : Measure Ω), ω ∈ D → ω ∉ N → U ω = V ω)
    (f g : Ω → ℝ) (X Y c : ℝ) :
    (ν : Measure Ω).real (D ∩ closedBox f g U X Y c) ≤
      (ν : Measure Ω).real (D ∩ closedBox f g V X Y c) + (ν : Measure Ω).real N := by
  refine le_trans ?_ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top (ν : Measure Ω) _)
  apply measure_mono_ae
  filter_upwards [he] with ω h
  change ω ∈ D ∩ closedBox f g U X Y c → ω ∈ (D ∩ closedBox f g V X Y c) ∪ N
  intro hω
  by_cases hn : ω ∈ N
  · exact Or.inr hn
  · refine Or.inl ⟨hω.1, hω.2.1, hω.2.2.1, ?_⟩
    rw [← h hω.1 hn]
    exact hω.2.2.2

private theorem bound {ν : ProbabilityMeasure Ω} {N : Set Ω} {U V : Ω → ℝ}
    (he : ∀ᵐ ω ∂(ν : Measure Ω), ω ∈ D → ω ∉ N → U ω = V ω)
    (f g : Ω → ℝ) (X Y c : ℝ) :
    |conditional ν D (closedBox f g U X Y c) - conditional ν D (closedBox f g V X Y c)| ≤
      (ν : Measure Ω).real N / (ν : Measure Ω).real D := by
  have h₁ := compare he f g X Y c
  have h₂ := compare (U := V) (V := U) (he.mono fun _ h hd hn => (h hd hn).symm) f g X Y c
  rw [conditional, conditional, ← sub_div, abs_div, abs_of_nonneg measureReal_nonneg]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

variable {ι : Type*} [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω} {L : Filter ι}
    {N : Set Ω} {U V : ι → Ω → ℝ}

/-- The exceptional set can be a closed level set containing a boundary,
even when it is larger than the topological frontier. The marks can
depend on the sample index. Only the limiting law must give N mass zero. -/
theorem difference (h : Tendsto μs L (𝓝 μ))
    (hD : (μ : Measure Ω) (frontier D) = 0) (hp : 0 < (μ : Measure Ω).real D)
    (hN : IsClosed N) (hn : (μ : Measure Ω) N = 0)
    (he : ∀ᶠ i in L, ∀ᵐ ω ∂(μs i : Measure Ω), ω ∈ D → ω ∉ N → U i ω = V i ω)
    (f g : Ω → ℝ) (X Y c : ℝ) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real D) ∧
      Tendsto (fun i => conditional (μs i) D (closedBox f g (U i) X Y c) -
        conditional (μs i) D (closedBox f g (V i) X Y c)) L (𝓝 0) := by
  have hd := event h hD
  have hb : (μ : Measure Ω) (frontier N) = 0 :=
    measure_mono_null (frontier_subset_closure.trans hN.closure_eq.subset) hn
  have ht := (event h hb).div hd hp.ne'
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hn, zero_div] at ht
  refine ⟨hd.eventually (lt_mem_nhds hp), (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (he.mono fun _ hi => bound hi f g X Y c) ht

end

end GrossCrossings.Directional.ThreeMarkReplacement
