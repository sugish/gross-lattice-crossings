import GrossCrossings.Directional.ThreeMarkContinuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real

/-!
# Regularity of the two triples of marked coordinates

The single almost-everywhere regularity input for the mark on the product
region also covers the second-length cut. The comparison on a prescribed
good set needs no measurability assumption on the alternative mark.
-/

namespace GrossCrossings.Directional.ThreeCoords

open MeasureTheory Set ThreeMarkContinuity

variable {Ω : Type*} {s t U V : Ω → ℝ} {G : Set Ω} {B : ℝ}

theorem product_eqOn (s t : Ω → ℝ) (hUV : ∀ ω ∈ G, U ω = V ω) :
    ∀ j, Set.EqOn (productCoords s t V j) (productCoords s t U j) G := by
  intro j ω hω
  fin_cases j
  · rfl
  · rfl
  · exact (hUV ω hω).symm

theorem second_eqOn (s t : Ω → ℝ) (B : ℝ) (hUV : ∀ ω ∈ G, U ω = V ω) :
    ∀ j, Set.EqOn (secondCoords s t V B j) (secondCoords s t U B j) G := by
  intro j ω hω
  fin_cases j
  · rfl
  · rfl
  · exact (hUV ω hω).symm

variable [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}

theorem product_measurable [OpensMeasurableSpace Ω] (hs : Continuous s)
    (ht : Continuous t) (hU : Measurable U) :
    ∀ j, Measurable (productCoords s t U j) := by
  intro j
  fin_cases j
  · exact (hs.measurable.div ht.measurable).pow_const (2 : ℕ)
  · exact (hs.measurable.mul (ht.measurable.pow_const (2 : ℕ))).pow_const (2 : ℕ)
  · exact hU

theorem second_measurable [OpensMeasurableSpace Ω] (hs : Continuous s)
    (ht : Continuous t) (hU : Measurable U) (B : ℝ) :
    ∀ j, Measurable (secondCoords s t U B j) := by
  intro j
  fin_cases j
  · exact (hs.measurable.div ht.measurable).pow_const (4 : ℕ)
  · exact (ht.measurable.div_const B).pow_const (6 : ℕ)
  · exact hU

theorem product_ae (hs : Continuous s) (ht : Continuous t) (hpos : ∀ ω, 0 < t ω)
    (hu : ∀ᵐ ω ∂μ, s ω * t ω ^ 2 ≤ 1 → ContinuousAt U ω) :
    ∀ j, ∀ᵐ ω ∂μ, ω ∈ interior {v | s v * t v ^ 2 ≤ 1} →
      ContinuousAt (productCoords s t U j) ω := by
  intro j
  filter_upwards [hu] with ω hω
  intro h
  have hmem := interior_subset h
  exact product_at_point hs.continuousAt ht.continuousAt (hpos ω) (hω hmem) j

/-- The ordered positive lengths obey s t² ≤ t³ ≤ 1 on the entire
second-length cut, including its boundary. -/
theorem second_ae (hs : Continuous s) (ht : Continuous t) (hpos : ∀ ω, 0 < t ω)
    (hst : ∀ ω, s ω ≤ t ω) (hB : B ∈ Ioc (0 : ℝ) 1)
    (hu : ∀ᵐ ω ∂μ, s ω * t ω ^ 2 ≤ 1 → ContinuousAt U ω) :
    ∀ j, ∀ᵐ ω ∂μ, ω ∈ interior {v | t v ≤ B} →
      ContinuousAt (secondCoords s t U B j) ω := by
  intro j
  filter_upwards [hu] with ω hω
  intro h
  have hmem := interior_subset h
  have hle : t ω ≤ 1 := (show t ω ≤ B from hmem).trans hB.2
  have hcut : s ω * t ω ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) ((hst ω).trans hle)).trans
      (pow_le_one₀ (hpos ω).le hle)
  exact second_at_point hs.continuousAt ht.continuousAt (hpos ω) hB.1 (hω hcut) j

end GrossCrossings.Directional.ThreeCoords
