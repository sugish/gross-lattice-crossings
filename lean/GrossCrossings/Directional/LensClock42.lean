import GrossCrossings.Directional.LensSphere31
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-! # A continuous clock for extending a homotopy

Project the zero set to the base along the compact time interval, then
separate its image from the prescribed closed set by Urysohn's lemma.
-/

namespace GrossCrossings.Directional.LensClock42

open LensSphere31

variable {X : Type} [TopologicalSpace X] [NormalSpace X] {k : ℕ}

theorem clock {A : Set X} (hA : IsClosed A) (F : X × unitInterval → E k × ℝ)
    (hc : Continuous F) (hn : ∀ x ∈ A, ∀ t, F (x,t) ≠ 0) :
    ∃ u : X → unitInterval, Continuous u ∧ (∀ x ∈ A, u x = 1) ∧
      ∀ x t, F (x,t) = 0 → u x = 0 := by
  let B := {z : X × unitInterval | F z = 0}
  have hB : IsClosed B := isClosed_eq hc continuous_const
  have hp : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B hB
  have hd : Disjoint (Prod.fst '' B) A := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x,t⟩, hz, rfl⟩ hx
    exact hn x hx t hz
  obtain ⟨f, h₀, h₁, hf⟩ := exists_continuous_zero_one_of_isClosed hp hA hd
  exact ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk hf,
    fun _ hx => Subtype.ext (h₁ hx),
    fun x t h => Subtype.ext (h₀ ⟨(x,t), h, rfl⟩)⟩

#print axioms clock

end GrossCrossings.Directional.LensClock42
