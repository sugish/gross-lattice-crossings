import GrossCrossings.Directional.LensConeOpen59
import GrossCrossings.Directional.LensConeBoundary59
import GrossCrossings.Directional.LensMVClass57

/-!
# A pair of spaces for the remaining relative Euler argument

The geometric construction gives a section of unit norm on the corner
and positive norm on the intersection of two open subsets. The implication
from this section to an algebraic class still requires cohomology.
-/

namespace GrossCrossings.Directional.LensCone59
open LensSphere31 LensMV57

variable {p n K : ℕ} [NeZero p]

def PairSection (p n K : ℕ) [NeZero p] : Prop :=
  ∃ s : Disk p n → Total p n K, Continuous s ∧
    (∀ t, projection p n K (s t) = t) ∧
    (∀ t, 0 < size p n K (s t) ↔ t ∈ U p n ∩ V p n) ∧
    ∀ z, size p n K (s (corner p n z)) = 1

theorem extend_section (h : LensSection36.HasSection p n K) : PairSection p n K := by
  obtain ⟨s,hc,hs,hn,_⟩ := of_section h
  refine ⟨s,hc,hs,?_,?_⟩
  · intro t
    induction t using Quot.inductionOn with
    | _ z =>
      rw [hn]
      change 0 < z.1.val * z.2.1.val ↔ 0 < z.1.val ∧ 0 < z.2.1.val
      rw [mul_pos_iff]
      exact or_iff_left (fun hneg => (not_lt_of_ge z.1.property.1) hneg.1)
  · intro z
    obtain ⟨v,rfl⟩ := (LensSection36.base_open p n).surjective z
    rw [corner_base,hn]
    exact one_mul (1 : ℝ)

/-- The missing topological implication is an explicit argument. -/
theorem section_class (hp : p.Prime) (ho : Odd p) (hk : n ≤ K)
    (he : PairSection p n K → ∃ u : Classes p n K, OnClass hp ho hk u) :
    SectionClass hp ho hk :=
  fun h => he (extend_section h)

#print axioms extend_section
#print axioms section_class

end GrossCrossings.Directional.LensCone59
