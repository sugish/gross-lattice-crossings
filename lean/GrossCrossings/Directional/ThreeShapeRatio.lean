import GrossCrossings.Directional.ThreeShapeEvent
import GrossCrossings.Directional.ThreeMarkedTransfer

/-!
# Conditional lower boxes from convergence of shape measures

Only the conditioning event and its intersections with the tested boxes
need to be saturated for the quotient map. Individual coordinates do not
have to descend to the quotient outside the conditioning event.
-/

namespace GrossCrossings.Directional.ThreeShapeRatio

open MeasureTheory Set Filter Topology ThreeConditionalPortmanteau

noncomputable section

variable {Ω X ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {π : Ω → X} {L : Filter ι} {νs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    {D : Set Ω} {F : Fin 3 → Ω → ℝ} {p : ℝ}

/-- Divide the two shape-event limits using the positive limiting mass of D. -/
theorem transfer (hπ : IsOpenQuotientMap π) (hπm : Measurable π)
    (h : Tendsto (fun i => (νs i).map hπm.aemeasurable) L (𝓝 (μ.map hπm.aemeasurable)))
    (hsat : ∀ a a', π a = π a' → (a ∈ D ↔ a' ∈ D))
    (hD : (μ : Measure Ω) (frontier D) = 0) (hp : 0 < (μ : Measure Ω).real D)
    (hsatBox : ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
      ∀ a a', π a = π a' → (a ∈ D ∩ box F (fun _ => 0) b ↔ a' ∈ D ∩ box F (fun _ => 0) b))
    (hfrontBox : ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
      (μ : Measure Ω) (frontier (D ∩ box F (fun _ => 0) b)) = 0)
    (hmass : (μ : Measure Ω).real D = p)
    (hbox : ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
      (μ : Measure Ω).real (D ∩ box F (fun _ => 0) b) = (∏ j, b j) * (μ : Measure Ω).real D) :
    ThreeMarkedTransfer.BoxLimit νs L D p F := by
  have hd := ThreeShapeEvent.tendsto_real hπ hπm h hsat hD
  refine ⟨hmass ▸ hd, hd.eventually (lt_mem_nhds hp), fun b hb => ?_⟩
  have hn := ThreeShapeEvent.tendsto_real hπ hπm h (hsatBox b hb) (hfrontBox b hb)
  have hr := hn.div hd hp.ne'
  rw [hbox b hb, mul_div_cancel_right₀ _ hp.ne'] at hr
  exact hr

end

end GrossCrossings.Directional.ThreeShapeRatio
