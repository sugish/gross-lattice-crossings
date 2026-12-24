import GrossCrossings.Directional.ThreeMarkedDensity
import GrossCrossings.Directional.ThreeMarkedMass
import GrossCrossings.Directional.ThreePoweredLaw

/-! # Two exact conditional laws from the primitive frame mean

The mean is for ordered saturated pairs. Neither a marked mean on
the reduced sector nor a distributional hypothesis on the angle is needed.
-/

namespace GrossCrossings.Directional.ThreeMarkedLaw

noncomputable section

open MeasureTheory ProbabilityTheory Set ThreeIncidence ThreeMarkPerturb
open ThreeMarkedMeasure ThreeZetaIntensity ThreePoweredBox ThreeFrameRealization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) primitiveIntensity)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω))

include hm hc hf

/-- The product cutoff and the second-length cutoff use the same
minimizing frame. The selection itself need not be measurable. -/
theorem product_of_events
    (hE : ∀ c x y, MeasurableSet {ω | markedEvent (productTest c x y) (f ω) (g ω)})
    {X Y c : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hC : c ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} = 1 / zetaThree ∧
    (μ[|{ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 2) (fun ω => (‖f ω‖ * ‖g ω‖ ^ 2) ^ 2)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  have hF := good_of_frame Λ hm hf
  refine ThreePoweredLaw.product Λ f g hc hF zetaThree_pos hE ?_ hC hX hY
  intro z hz x hx y hy
  exact (product_mean_closed Λ hm hc hF hz.2 x hy.2).trans
    (ThreeMarkedMass.product (ThreeMarkedDensity.eq_density hz) hz hx hy)

/-- The cutoff B may equal one, where strict plane uniqueness
is only asserted off a null set. -/
theorem second_of_events {B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    (hE : ∀ t x c, MeasurableSet {ω | markedEvent (lengthTest t x c) (f ω) (g ω)})
    {X Y c : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hC : c ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖g ω‖ ≤ B} = B^6 / (2 * zetaThree) ∧
    (μ[|{ω | ‖g ω‖ ≤ B}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 4) (fun ω => (‖g ω‖ / B) ^ 6)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  have hF := good_of_frame Λ hm hf
  refine ThreePoweredLaw.second Λ f g hc hF zetaThree_pos hB hB1 hE ?_ hC hX hY
  intro t ht x hx z hz
  have ht1 := ht.2.trans hB1
  exact (length_mean_closed Λ hm hc hF hz.2 ht1 x).trans
    (ThreeMarkedMass.second (ThreeMarkedDensity.eq_density hz) hz ⟨ht.1, ht1⟩ hx)

/-- On a complete finite measure space the event hypotheses follow
from the primitive frame mean, including for an arbitrary choice of signs. -/
theorem product [μ.IsComplete]
    {X Y c : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hC : c ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} = 1 / zetaThree ∧
    (μ[|{ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 2) (fun ω => (‖f ω‖ * ‖g ω‖ ^ 2) ^ 2)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c :=
  product_of_events Λ hm hc hf (product_measurable Λ hm hc (good_of_frame Λ hm hf)) hX hY hC

/-- The corresponding law for a bound on the second minimum. -/
theorem second [μ.IsComplete] {B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    {X Y c : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hC : c ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖g ω‖ ≤ B} = B^6 / (2 * zetaThree) ∧
    (μ[|{ω | ‖g ω‖ ≤ B}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 4) (fun ω => (‖g ω‖ / B) ^ 6)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c :=
  second_of_events Λ hm hc hf hB hB1
    (length_measurable Λ hm hc (good_of_frame Λ hm hf)) hX hY hC

end

end GrossCrossings.Directional.ThreeMarkedLaw
