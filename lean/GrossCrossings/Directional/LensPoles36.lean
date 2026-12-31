import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensSelector36
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Selecting a nonzero equatorial component from a family of paths

A path may hit either suspension pole, but must not hit both. The parameter
set of paths avoiding a specified pole is open by compactness of the time
interval. On the overlap every time has a nonzero equatorial component.
-/

namespace GrossCrossings.Directional.LensPoles36

open LensSphere31 LensData31

/-- The complement of the projection of the closed hitting set is open. -/
theorem isOpen_avoid {X : Type*} [TopologicalSpace X]
    {H : X × unitInterval → ℝ} (hH : Continuous H) (c : ℝ) :
    IsOpen {x | ∀ t, H (x, t) ≠ c} := by
  have h : IsClosed {z | H z = c} := isClosed_eq hH continuous_const
  have heq : {x | ∀ t, H (x, t) ≠ c} = (Prod.fst '' {z | H z = c})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image]
    constructor
    · rintro ht ⟨⟨y, t⟩, hy, rfl⟩
      exact ht t hy
    · intro hn t ht
      exact hn ⟨(x, t), ht, rfl⟩
  rw [heq]
  exact (isClosedMap_fst_of_compactSpace _ h).isOpen_compl

/-- A difference map follows when the two endpoint conditions hold and
no individual path visits both poles, in either order. -/
theorem difference {p q k : ℕ} [NeZero p]
    (V : (S q × S q) × unitInterval → E k)
    (H : (S q × S q) × unitInterval → ℝ) (hV : Continuous V) (hH : Continuous H)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t))
    (hi : ∀ (a b : C p) x y t, H ((a • x, b • y), t) = H ((x, y), t))
    (hu : ∀ z, ‖V z‖ ^ 2 + H z ^ 2 = 1)
    (h0 : ∀ x, -1 < H (x, 0)) (h1 : ∀ x, H (x, 1) < 1)
    (havoid : ∀ x s t, H (x, s) = 1 → H (x, t) ≠ -1) : Difference p q k := by
  let A : Set (S q × S q) := {x | ∀ t, H (x, t) ≠ 1}
  let B : Set (S q × S q) := {x | ∀ t, H (x, t) ≠ -1}
  have hn (z) (hpos : H z ≠ 1) (hneg : H z ≠ -1) : V z ≠ 0 := by
    intro hz
    have ht := hu z
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at ht
    exact (sq_eq_one_iff.mp ht).elim hpos hneg
  refine LensSelector36.difference V hV he A B (isOpen_avoid hH 1) (isOpen_avoid hH (-1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b x y hx t
    rw [hi]
    exact hx t
  · intro a b x y hx t
    rw [hi]
    exact hx t
  · intro x
    by_cases hp : ∃ s, H (x, s) = 1
    · obtain ⟨s, hs⟩ := hp
      exact Or.inr (fun t => havoid x s t hs)
    · exact Or.inl (fun t ht => hp ⟨t, ht⟩)
  · exact fun x hx => hn _ (hx 0) (h0 x).ne'
  · exact fun x hx => hn _ (h1 x).ne (hx 1)
  · exact fun x hx t => hn _ (hx.1 t) (hx.2 t)

#print axioms difference

end GrossCrossings.Directional.LensPoles36
