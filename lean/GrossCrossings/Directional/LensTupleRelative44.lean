import GrossCrossings.Directional.LensRelativeOrbit43
import GrossCrossings.Directional.LensTupleAction44

/-! # Relative separation of a labelled family on the product skeleton

Only the labels move in the separation argument. Each of the two
base actions preserves the entire indexed orbit of input values, so
both symmetries persist throughout the deformation.
-/

namespace GrossCrossings.Directional.LensTupleRelative44

open LensSphere31 LensNormalize39 LensProductDomain43 LensTupleAction44 LensOrbitFold40

attribute [local instance] labelAction labelSMul continuous_label

variable {p N k n : ℕ} [Fintype (C p)] {L : Type*}
    [Group L] [Fintype L] [TopologicalSpace L] [DiscreteTopology L]

theorem separate (F : (B p N k × L) × unitInterval → E n × ℝ)
    (hc : Continuous F) (hu : ∀ z, normSq (F z) = 1)
    (hL : ∀ (b : C p) (x : B p N k) l t, F ((b • x,l),t) = F ((x,l),t))
    (hR : ∀ (b : C p) x l t, F ((right b x,l),t) = F ((x,l),t))
    (a : (B p N k × L) × unitInterval → E n)
    (ha : Continuous a) (hclose : ∀ z, dist (a z) (F z).1 < 1 / 2)
    (hsep : ∀ g : L, g ≠ 1 → ∀ z t, a (z,t) ≠ 0 ∨ a (g • z,t) ≠ 0)
    (haL : ∀ (b : C p) (x : B p N k) l t, a ((b • x,l),t) = a ((x,l),t))
    (haR : ∀ (b : C p) x l t, a ((right b x,l),t) = a ((x,l),t)) :
    ∃ H : ((B p N k × L) × unitInterval) × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧ (∀ z, H (z,0) = F z) ∧
      (∀ z, F z = (0,-1) ∨ LensRetime43.Alone L F z → ∀ u, H (z,u) = F z) ∧
      (∀ t, Sparse L (fun z => H ((z,t),1))) ∧
      (∀ (b : C p) (x : B p N k) l t u, H (((b • x,l),t),u) = H (((x,l),t),u)) ∧
      ∀ (b : C p) x l t u, H (((right b x,l),t),u) = H (((x,l),t),u) := by
  obtain ⟨H, hH, hv, h₀, hfix, hs, heq⟩ :=
    LensRelativeOrbit43.separate L F a hc ha hu hclose hsep
  refine ⟨H, hH, hv, h₀, hfix, hs, ?_, ?_⟩
  · intro b x l t
    exact heq ((b • x,l),t) ((x,l),t) (fun g => hL b x (g * l) t) (haL b x l t)
  · intro b x l t
    exact heq ((right b x,l),t) ((x,l),t) (fun g => hR b x (g * l) t) (haR b x l t)

#print axioms separate

end GrossCrossings.Directional.LensTupleRelative44
