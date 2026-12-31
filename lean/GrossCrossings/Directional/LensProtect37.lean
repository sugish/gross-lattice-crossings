import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Group.Basic

/-! Openness of the parameters avoiding zeroes on compact families of time slices. -/

namespace GrossCrossings.Directional.LensProtect37

variable {X U F : Type*} [TopologicalSpace X] [TopologicalSpace U] [NormedAddCommGroup F]

def Guard (H : X × unitInterval → ℝ) (f : X × unitInterval → F) : Prop :=
  ∀ x t, H (x, t) = 0 → f (x, t) ≠ 0

def Clear (H : X × unitInterval → ℝ) (D : Set X) (f : X × unitInterval → F) : Prop :=
  ∀ x ∈ D, ∀ s t : unitInterval, 0 ≤ H (x, s) → H (x, t) ≤ 0 →
    f (x, s) ≠ 0 ∨ f (x, t) ≠ 0

variable {H : X × unitInterval → ℝ} {D : Set X} {V : U → X × unitInterval → F}

theorem isOpen_guard [CompactSpace X] (hH : Continuous H)
    (hV : Continuous (Function.uncurry V)) :
    IsOpen {u : U | Guard H (V u)} := by
  let bad := {z : U × X × unitInterval | H z.2 = 0 ∧ V z.1 z.2 = 0}
  have hbad : IsClosed bad :=
    (isClosed_eq (hH.comp continuous_snd) continuous_const).inter
      (isClosed_eq hV continuous_const)
  have he : {u : U | Guard H (V u)} = (Prod.fst '' bad)ᶜ := by
    ext u
    constructor
    · rintro hu ⟨⟨v, x, t⟩, ⟨h₁, h₂⟩, rfl⟩
      exact hu x t h₁ h₂
    · intro hu x t h₁ h₂
      exact hu ⟨(u, x, t), ⟨h₁, h₂⟩, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad hbad).isOpen_compl

/-- Compactness of D itself suffices, even if X is not Hausdorff. -/
theorem isOpen_clear (hH : Continuous H) (hV : Continuous (Function.uncurry V))
    (hD : IsCompact D) : IsOpen {u : U | Clear H D (V u)} := by
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD
  let s := fun z : U × ↥D × unitInterval × unitInterval => (z.2.1.val, z.2.2.1)
  let t := fun z : U × ↥D × unitInterval × unitInterval => (z.2.1.val, z.2.2.2)
  have hs : Continuous s :=
    (continuous_subtype_val.comp continuous_snd.fst).prodMk continuous_snd.snd.fst
  have ht : Continuous t :=
    (continuous_subtype_val.comp continuous_snd.fst).prodMk continuous_snd.snd.snd
  let bad := {z : U × ↥D × unitInterval × unitInterval |
    0 ≤ H (s z) ∧ H (t z) ≤ 0 ∧ V z.1 (s z) = 0 ∧ V z.1 (t z) = 0}
  have hbad : IsClosed bad :=
    (isClosed_le continuous_const (hH.comp hs)).inter
      ((isClosed_le (hH.comp ht) continuous_const).inter
        ((isClosed_eq (hV.comp (continuous_fst.prodMk hs)) continuous_const).inter
          (isClosed_eq (hV.comp (continuous_fst.prodMk ht)) continuous_const)))
  have he : {u : U | Clear H D (V u)} = (Prod.fst '' bad)ᶜ := by
    ext u
    constructor
    · rintro hu ⟨⟨v, x, a, b⟩, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
      exact (hu x.val x.property a b h₁ h₂).elim (fun h => h h₃) (fun h => h h₄)
    · intro hu x hx a b h₁ h₂
      by_cases h₃ : V u (x, a) = 0
      · exact Or.inr fun h₄ => hu ⟨(u, ⟨x, hx⟩, a, b), ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
      · exact Or.inl h₃
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad hbad).isOpen_compl

theorem isOpen_good [CompactSpace X] (hH : Continuous H)
    (hV : Continuous (Function.uncurry V)) (hD : IsCompact D) :
    IsOpen {u : U | Guard H (V u) ∧ Clear H D (V u)} :=
  (isOpen_guard hH hV).inter (isOpen_clear hH hV hD)

#print axioms isOpen_good

end GrossCrossings.Directional.LensProtect37
