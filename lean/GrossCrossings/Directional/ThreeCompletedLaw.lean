import GrossCrossings.Directional.ThreeMarkedLaw
import GrossCrossings.Directional.ThreeFrameCompletion

/-!
# Conditional laws on the original finite measure space

The two lengths are measurable even for a nonmeasurable choice of
minimizing frame. Thus the conditioning sets are measurable before
completion. Apply the marked laws on the completion and return the
conditional masses to the original measure, without asserting that
every selected mark is Borel measurable there.
-/

namespace GrossCrossings.Directional.ThreeCompletedLaw

open MeasureTheory ProbabilityTheory Set ThreeIncidence ThreeMarkPerturb
open ThreeZetaIntensity ThreePoweredBox ThreeFrameRealization ThreeFrameCompletion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Λ : Ω → Lattice)
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) primitiveIntensity)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω))

include hm hf

private theorem lengths_measurable :
    Measurable (fun ω => (‖f ω‖, ‖g ω‖)) :=
  Minima.measurable (Λ := Λ) (fun ω => ⟨f ω, g ω, hf ω, rfl⟩) hm

theorem product_measurable : MeasurableSet {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} := by
  have h := lengths_measurable Λ hm hf
  exact measurableSet_le (h.fst.mul (h.snd.pow_const 2)) measurable_const

theorem second_measurable (B : ℝ) : MeasurableSet {ω | ‖g ω‖ ≤ B} :=
  measurableSet_le (lengths_measurable Λ hm hf).snd measurable_const

variable [IsFiniteMeasure μ] [hd : ∀ ω, DiscreteTopology (Λ ω)]
    [hz : ∀ ω, IsZLattice ℝ (Λ ω)]

include hc

/-- The product cutoff on the original sample space. -/
theorem product
    {X Y c : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hC : c ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} = 1 / zetaThree ∧
    (μ[|{ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 2) (fun ω => (‖f ω‖ * ‖g ω‖ ^ 2) ^ 2)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  let _ := finite_completion μ
  let _ : ∀ ω : NullMeasurableSpace Ω μ, DiscreteTopology (Λ ω) := hd
  let _ : ∀ ω : NullMeasurableSpace Ω μ, IsZLattice ℝ (Λ ω) := hz
  have hD := product_measurable Λ hm hf
  have h := ThreeMarkedLaw.product (Ω := NullMeasurableSpace Ω μ) (μ := μ.completion)
    Λ (frameMean_completion hm) hc hf hX hY hC
  exact ⟨h.1, (cond_real_completion (μ := μ) hD _).symm.trans h.2⟩

/-- The second-length cutoff on the original sample space. -/
theorem second {B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    {X Y c : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) (hY : Y ∈ Icc (0 : ℝ) 1)
    (hC : c ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖g ω‖ ≤ B} = B^6 / (2 * zetaThree) ∧
    (μ[|{ω | ‖g ω‖ ≤ B}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 4) (fun ω => (‖g ω‖ / B) ^ 6)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  let _ := finite_completion μ
  let _ : ∀ ω : NullMeasurableSpace Ω μ, DiscreteTopology (Λ ω) := hd
  let _ : ∀ ω : NullMeasurableSpace Ω μ, IsZLattice ℝ (Λ ω) := hz
  have hD := second_measurable Λ hm hf B
  have h := ThreeMarkedLaw.second (Ω := NullMeasurableSpace Ω μ) (μ := μ.completion)
    Λ (frameMean_completion hm) hc hf hB hB1 hX hY hC
  exact ⟨h.1, (cond_real_completion (μ := μ) hD _).symm.trans h.2⟩

end GrossCrossings.Directional.ThreeCompletedLaw
