import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# From lower boxes of the unit cube to all lower orthants

Only the limiting probability must be supported on the cube. The full
cube is one of the tested boxes, so the exterior mass tends to zero.
-/

namespace GrossCrossings.Directional.ThreeCubeOrthant

open Set MeasureTheory Filter Topology

variable {ι : Type*} {ν : ι → ProbabilityMeasure (Fin 3 → ℝ)}
  {μ : ProbabilityMeasure (Fin 3 → ℝ)} {l : Filter ι}

/-- The box clipped at one captures the orthant up to exterior mass. -/
theorem clip (ρ : ProbabilityMeasure (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (ρ : Measure _).real (Icc 0 (x ⊓ 1)) ≤ (ρ : Measure _).real (Iic x) ∧
    (ρ : Measure _).real (Iic x) ≤
      (ρ : Measure _).real (Icc 0 (x ⊓ 1)) + (1 - (ρ : Measure (Fin 3 → ℝ)).real (Icc 0 1)) := by
  constructor
  · exact measureReal_mono (fun _ hy => hy.2.trans inf_le_left)
  · have h : Iic x ⊆ Icc 0 (x ⊓ 1) ∪ (Icc (0 : Fin 3 → ℝ) 1)ᶜ := by
      intro y hy
      by_cases hc : y ∈ Icc (0 : Fin 3 → ℝ) 1
      · exact Or.inl ⟨hc.1, le_inf hy hc.2⟩
      · exact Or.inr hc
    rw [← probReal_compl_eq_one_sub measurableSet_Icc]
    exact (measureReal_mono h).trans (measureReal_union_le _ _)

/-- Convergence for every rectangular lower orthant, including thresholds
with a negative coordinate, from convergence on closed lower boxes. -/
theorem orthant (hs : (μ : Measure (Fin 3 → ℝ)).real (Icc 0 1) = 1)
    (h : ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
      Tendsto (fun i => (ν i : Measure _).real (Icc 0 b)) l
        (𝓝 ((μ : Measure _).real (Icc 0 b)))) (x : Fin 3 → ℝ) :
    Tendsto (fun i => (ν i : Measure _).real (Iic x)) l
      (𝓝 ((μ : Measure _).real (Iic x))) := by
  have hbox : Tendsto (fun i => (ν i : Measure _).real (Icc 0 (x ⊓ 1))) l
      (𝓝 ((μ : Measure _).real (Icc 0 (x ⊓ 1)))) := by
    by_cases h₀ : 0 ≤ x ⊓ 1
    · exact h _ (fun j => ⟨h₀ j, (show x ⊓ 1 ≤ (1 : Fin 3 → ℝ) from inf_le_right) j⟩)
    · simp only [Icc_eq_empty h₀, measureReal_empty]
      exact tendsto_const_nhds
  have hfull := h 1 (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hupper := hbox.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hfull)
  have hle := (clip μ x).2
  rw [hs, sub_self, add_zero] at hle hupper
  rw [le_antisymm hle (clip μ x).1]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hbox hupper
    (fun i => (clip (ν i) x).1) (fun i => (clip (ν i) x).2)

end GrossCrossings.Directional.ThreeCubeOrthant
