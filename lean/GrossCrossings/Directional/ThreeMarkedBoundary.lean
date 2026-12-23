import GrossCrossings.Directional.ThreeFrameRealization

/-! # Null boundaries for conditioning by the two ambient lengths

Specialize the existing primitive-frame null-set argument to chosen
shortest pairs. Only the limiting ensemble needs this property.
-/

namespace GrossCrossings.Directional.ThreeMarkedBoundary

open MeasureTheory ThreeFrameRealization ThreeNull
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : ℝ≥0∞}
    (Λ : Ω → Submodule ℤ E) {f g : Ω → E}
    (hm : FrameMean μ (primitive ∘ Λ) κ)
    (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω))

include hm hf

theorem boundaries (b : ℝ) :
    μ {ω | ‖f ω‖ * ‖g ω‖ ^ 2 = 1} = 0 ∧ μ {ω | ‖g ω‖ = b} = 0 := by
  have h : Minima Λ (fun ω => (‖f ω‖, ‖g ω‖)) := fun ω => ⟨_, _, hf ω, rfl⟩
  have he := hm.ae_lengths h.realized 0 b
  have hp : ∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≠ 1 := he.mono fun _ hω => hω.2.2.2
  have ht : ∀ᵐ ω ∂μ, ‖g ω‖ ≠ b := he.mono fun _ hω => hω.2.2.1
  simpa only [ae_iff, ne_eq, not_not] using And.intro hp ht

theorem product_null : μ {ω | ‖f ω‖ * ‖g ω‖ ^ 2 = 1} = 0 :=
  (boundaries Λ hm hf 0).1

theorem length_null (b : ℝ) : μ {ω | ‖g ω‖ = b} = 0 :=
  (boundaries Λ hm hf b).2

omit hm hf in
private theorem cut_ae {F : Ω → ℝ} {a : ℝ} (h : μ {ω | F ω = a} = 0) :
    {ω | F ω < a} =ᵐ[μ] {ω | F ω ≤ a} := by
  have hn : ∀ᵐ ω ∂μ, F ω ≠ a := by simpa only [ae_iff, ne_eq, not_not] using h
  filter_upwards [hn] with ω hω
  exact propext (show F ω < a ↔ F ω ≤ a from ⟨le_of_lt, fun hl => lt_of_le_of_ne hl hω⟩)

theorem product_cut :
    {ω | ‖f ω‖ * ‖g ω‖ ^ 2 < 1} =ᵐ[μ] {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} :=
  cut_ae (F := fun ω => ‖f ω‖ * ‖g ω‖ ^ 2) (product_null Λ hm hf)

theorem length_cut (b : ℝ) : {ω | ‖g ω‖ < b} =ᵐ[μ] {ω | ‖g ω‖ ≤ b} :=
  cut_ae (F := fun ω => ‖g ω‖) (length_null Λ hm hf b)

end GrossCrossings.Directional.ThreeMarkedBoundary
