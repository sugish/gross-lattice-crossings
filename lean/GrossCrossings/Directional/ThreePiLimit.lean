import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# From half-open boxes to weak convergence

Half-open boxes form a measurable π-system containing arbitrarily small
neighborhoods. In particular the weak-convergence criterion needs neither
a density nor a no-atoms assumption on any of the probability measures.
-/

namespace GrossCrossings.Directional.ThreePiLimit

open MeasureTheory Set Filter Topology

noncomputable section

abbrev E := Fin 3 → ℝ

private def rect (a b : E) : Set E := {x : E | ∀ j, a j < x j ∧ x j ≤ b j}

private def boxes : Set (Set E) :=
  {s | ∃ a b : E, (∀ j, a j < b j) ∧ s = rect a b}

private theorem pi_boxes : IsPiSystem boxes := by
  rintro _ ⟨a, b, _, rfl⟩ _ ⟨c, d, _, rfl⟩ ⟨x, hx, hx'⟩
  refine ⟨fun j => max (a j) (c j), fun j => min (b j) (d j), ?_, ?_⟩
  · intro j
    exact lt_of_lt_of_le (max_lt (hx j).1 (hx' j).1) (le_min (hx j).2 (hx' j).2)
  · ext y
    constructor
    · rintro ⟨hy, hy'⟩ j
      exact ⟨max_lt (hy j).1 (hy' j).1, le_min (hy j).2 (hy' j).2⟩
    · intro hy
      exact ⟨fun j => ⟨(max_lt_iff.mp (hy j).1).1, (le_min_iff.mp (hy j).2).1⟩,
        fun j => ⟨(max_lt_iff.mp (hy j).1).2, (le_min_iff.mp (hy j).2).2⟩⟩

private theorem measurable_boxes : ∀ s ∈ boxes, MeasurableSet s := by
  rintro _ ⟨a, b, _, rfl⟩
  have heq : rect a b = ⋂ j, (fun x : E => x j) ⁻¹' Ioc (a j) (b j) := by
    ext x
    rw [mem_iInter]
    rfl
  rw [heq]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Ioc

private theorem small_boxes (u : Set E) (hu : IsOpen u) (x : E) (hx : x ∈ u) :
    ∃ s ∈ boxes, s ∈ 𝓝 x ∧ s ⊆ u := by
  obtain ⟨ε, he, he'⟩ := Metric.isOpen_iff.mp hu x hx
  let a : E := fun j => x j - ε / 2
  let b : E := fun j => x j + ε / 2
  have ha (j : Fin 3) : a j < x j := sub_lt_self _ (half_pos he)
  have hb (j : Fin 3) : x j < b j := lt_add_of_pos_right _ (half_pos he)
  refine ⟨rect a b, ⟨a, b, fun j => (ha j).trans (hb j), rfl⟩, ?_, ?_⟩
  · change ∀ᶠ y in 𝓝 x, ∀ j, a j < y j ∧ y j ≤ b j
    apply eventually_all.mpr
    intro j
    exact (continuous_apply j).continuousAt.preimage_mem_nhds (Ioc_mem_nhds (ha j) (hb j))
  · intro y hy
    apply he'
    rw [Metric.mem_ball, dist_pi_lt_iff he]
    intro j
    rw [Real.dist_eq, abs_lt]
    have h : x j - ε / 2 < y j ∧ y j ≤ x j + ε / 2 := hy j
    constructor <;> linarith

/-- Convergence of the masses of all nonempty half-open boxes implies
weak convergence of the full probability laws. -/
theorem weak {ι : Type*} {ν : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {l : Filter ι} [l.IsCountablyGenerated]
    (h : ∀ a b : E, (∀ j, a j < b j) →
      Tendsto (fun i => (ν i : Measure E).real {x : E | ∀ j, a j < x j ∧ x j ≤ b j})
        l (𝓝 ((μ : Measure E).real {x : E | ∀ j, a j < x j ∧ x j ≤ b j}))) :
    Tendsto ν l (𝓝 μ) := by
  apply pi_boxes.tendsto_probabilityMeasure_of_tendsto_of_mem measurable_boxes small_boxes
  rintro _ ⟨a, b, hab, rfl⟩
  exact NNReal.tendsto_coe.mp (h a b hab)

end

end GrossCrossings.Directional.ThreePiLimit
