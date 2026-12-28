import GrossCrossings.Directional.WindowTies

/-!
# Exceptional configurations at the window endpoints

The primitive-frame mean rules out a nonzero orthogonal pair and any
independent equal-length pair, in particular a hexagonal pair. There is
no primitivity or radius restriction on the witnesses. The exceptional
event is outer null, so no prior measurability of the event is needed.
-/

namespace GrossCrossings.Directional.WindowExceptional

open MeasureTheory ThreeIncidence ThreeNull ThreeFrameRealization
open scoped ENNReal RealInnerProductSpace

noncomputable section

/-- Orthogonality would make the sum and the difference tie. -/
theorem no_right {L : Lattice}
    (hu : ∀ x ∈ L, ∀ y ∈ L, ‖x‖ = ‖y‖ → x = y ∨ x = -y)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ⟪x,y⟫ ≠ 0 := by
  intro h
  have he : ‖x + y‖ = ‖x - y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, norm_sub_sq_real, h, mul_zero, add_zero, sub_zero]
  rcases hu _ (L.add_mem hx hy) _ (L.sub_mem hx hy) he with h' | h'
  · apply hy0
    apply smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0)
    calc
      (2 : ℝ) • y = (x + y) - (x - y) := by module
      _ = (2 : ℝ) • (0 : E) := by rw [h', sub_self, smul_zero]
  · apply hx0
    apply smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0)
    calc
      (2 : ℝ) • x = (x + y) + (x - y) := by module
      _ = (2 : ℝ) • (0 : E) := by rw [h', neg_add_cancel, smul_zero]

theorem no_equal {L : Lattice}
    (hu : ∀ x ∈ L, ∀ y ∈ L, ‖x‖ = ‖y‖ → x = y ∨ x = -y)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) (hi : LinearIndependent ℝ ![x,y]) :
    ‖x‖ ≠ ‖y‖ := by
  have hx0 : x ≠ 0 := hi.ne_zero 0
  intro he
  rcases hu x hx y hy he with h | h
  · exact (LinearIndependent.pair_iff' hx0).mp hi 1 (by rw [one_smul, h])
  · exact (LinearIndependent.pair_iff' hx0).mp hi (-1) (by rw [neg_one_smul, h, neg_neg])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {intensity : ℝ≥0∞}

/-- A single null set suffices simultaneously for all scales. -/
theorem equal_or_right_null (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    (hm : FrameMean μ (primitive ∘ Λ) intensity) :
    μ {ω | ∃ x ∈ Λ ω, ∃ y ∈ Λ ω,
      (LinearIndependent ℝ ![x,y] ∧ ‖x‖ = ‖y‖) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ ⟪x,y⟫ = 0)} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (WindowTies.ae_unique Λ hm))
  rintro ω ⟨x,hx,y,hy,h⟩ hu
  rcases h with ⟨hi,he⟩ | ⟨hx0,hy0,he⟩
  · exact no_equal hu hx hy hi he
  · exact no_right hu hx hy hx0 hy0 he

end
end GrossCrossings.Directional.WindowExceptional
