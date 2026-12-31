import GrossCrossings.Directional.LensSelector36
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Selecting a nonzero vector using the sign of a height function

A zero of the vector component is allowed on at most one of the two
closed half-axes along each path. The endpoints have opposite heights.
The vector and height need no joint normalization.
-/

namespace GrossCrossings.Directional.LensSigned37

open LensSphere31

private theorem isOpen_avoid {X : Type*} [TopologicalSpace X] {k : ℕ}
    {V : X × unitInterval → E k} {H : X × unitInterval → ℝ}
    (hV : Continuous V) (hH : Continuous H) {D : Set ℝ} (hD : IsClosed D) :
    IsOpen {x | ∀ t, H (x, t) ∈ D → V (x, t) ≠ 0} := by
  have hc : IsClosed {z | H z ∈ D ∧ V z = 0} :=
    (hD.preimage hH).inter (isClosed_eq hV continuous_const)
  have hset : {x | ∀ t, H (x, t) ∈ D → V (x, t) ≠ 0} =
      (Prod.fst '' {z | H z ∈ D ∧ V z = 0})ᶜ := by
    ext x
    constructor
    · rintro h ⟨⟨y, t⟩, ⟨ht, hv⟩, rfl⟩
      exact h t ht hv
    · intro h t ht hv
      exact h ⟨(x, t), ⟨ht, hv⟩, rfl⟩
  rw [hset]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

/-- Opposite endpoint signs give a difference map if no path meets both
closed half-axes, even at distinct times. -/
theorem difference {p q k : ℕ} [NeZero p]
    (V : (S q × S q) × unitInterval → E k)
    (H : (S q × S q) × unitInterval → ℝ) (hV : Continuous V) (hH : Continuous H)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t))
    (hi : ∀ (a b : C p) x y t, H ((a • x, b • y), t) = H ((x, y), t))
    (h0 : ∀ x, 0 < H (x, 0)) (h1 : ∀ x, H (x, 1) < 0)
    (hclear : ∀ x, ∀ s t, 0 ≤ H (x, s) → H (x, t) ≤ 0 →
      V (x, s) ≠ 0 ∨ V (x, t) ≠ 0) : LensData31.Difference p q k := by
  let avoid (D : Set ℝ) := {x | ∀ t, H (x, t) ∈ D → V (x, t) ≠ 0}
  have inv (D : Set ℝ) (a b : C p) (x y : S q) (hx : (x, y) ∈ avoid D) :
      (a • x, b • y) ∈ avoid D := by
    intro t ht
    rw [hi] at ht
    rw [he]
    exact smul_ne_zero (Units.ne_zero _) (hx t ht)
  refine LensSelector36.difference V hV he (avoid (Set.Ici 0)) (avoid (Set.Iic 0))
    (isOpen_avoid hV hH isClosed_Ici) (isOpen_avoid hV hH isClosed_Iic)
    (inv _) (inv _) ?_ ?_ ?_ ?_
  · intro x
    by_cases ha : ∃ s, 0 ≤ H (x, s) ∧ V (x, s) = 0
    · obtain ⟨s, hs, hv⟩ := ha
      exact Or.inr fun t ht => (hclear x s t hs ht).resolve_left (not_not.mpr hv)
    · exact Or.inl fun s hs hv => ha ⟨s, hs, hv⟩
  · exact fun x hx => hx 0 (h0 x).le
  · exact fun x hx => hx 1 (h1 x).le
  · exact fun x hx t => (le_total 0 (H (x, t))).elim (hx.1 t) (hx.2 t)

#print axioms difference

end GrossCrossings.Directional.LensSigned37
