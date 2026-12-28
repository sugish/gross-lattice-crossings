import GrossCrossings.Directional.ThreeOrthantBox
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# From lower orthants to half-open boxes

In the coordinatewise partial order the intersection of two lower
orthants uses the pointwise minimum. Finite inclusion-exclusion therefore
gives convergence for unions, even when the orthants overlap. Removing
the three smaller orthants recovers the desired half-open convention, with
no restriction on boundary atoms or on the convergence filter.
-/

namespace GrossCrossings.Directional.ThreeOrthantUnion

open MeasureTheory Set Filter
open scoped Topology

abbrev E := Fin 3 → ℝ

variable {ι : Type*} {ν : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} {l : Filter ι}

/-- Lower orthants form a π-system in the product order. -/
theorem orthants : IsPiSystem (range Iic : Set (Set E)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
  exact ⟨x ⊓ y, Iic_inter_Iic.symm⟩

/-- Convergence for a finite union of lower orthants, allowing repetitions. -/
theorem unions (h : ∀ x : E, Tendsto (fun i => (ν i : Measure E).real (Iic x)) l
    (𝓝 ((μ : Measure E).real (Iic x)))) {κ : Type*} [Fintype κ] (x : κ → E) :
    Tendsto (fun i => (ν i : Measure E).real (⋃ j, Iic (x j))) l
      (𝓝 ((μ : Measure E).real (⋃ j, Iic (x j)))) := by
  classical
  let t := Finset.univ.image (fun j => Iic (x j))
  have ht : ∀ s ∈ t, s ∈ (range Iic : Set (Set E)) := by
    intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x j, rfl⟩
  have he : (⋃ s ∈ t, s) = ⋃ j, Iic (x j) := by
    ext y
    simp [t]
  rw [← he]
  apply orthants.tendsto_measureReal_biUnion ht
  · rintro _ ⟨z, rfl⟩
    exact measurableSet_Iic
  · rintro _ ⟨z, rfl⟩
    exact h z

/-- Lower boundaries are excluded and upper boundaries included in every
coordinate. The subtraction is exact for each individual measure. -/
theorem boxes (h : ∀ x : E, Tendsto (fun i => (ν i : Measure E).real (Iic x)) l
    (𝓝 ((μ : Measure E).real (Iic x)))) (a b : E) (hab : ∀ j, a j < b j) :
    Tendsto (fun i => (ν i : Measure E).real {x : E | ∀ j, a j < x j ∧ x j ≤ b j}) l
      (𝓝 ((μ : Measure E).real {x : E | ∀ j, a j < x j ∧ x j ≤ b j})) := by
  have hs := ThreeOrthantBox.union_subset a b hab
  have hm := ThreeOrthantBox.measurable_union a b
  have hd (ρ : ProbabilityMeasure E) :=
    measureReal_sdiff (μ := (ρ : Measure E)) hs hm
  simp_rw [ThreeOrthantBox.box_eq a b hab, hd]
  exact (h b).sub (unions h (fun j => Function.update b j (a j)))

end GrossCrossings.Directional.ThreeOrthantUnion
