import GrossCrossings.Directional.LensHom39
import GrossCrossings.Directional.LensLocalSmash40

/-!
# Local smash products as sections and paths

Only the inputs on the prescribed sublevels need to be continuous,
sphere-valued and equivariant. On a cylinder, both the sublevels and
the input maps are taken on the whole cylinder, including the time variable.
-/

noncomputable section

namespace GrossCrossings.Directional.LensLocalPath40

open LensSphere31 LensPoleClass38 LensLocalSmash40 LensNormalize39

variable {p q t n m : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- Restrict the two scalar actions to the chosen invariant set. -/
def act (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (a b : C p) (z : Z) : Z :=
  ⟨(a • z.val.1, b • z.val.2), hs a b _ _ z.property⟩

/-- The sublevel conditions used to extend a local product by the south pole. -/
structure Conditions {X : Type*} [TopologicalSpace X] (dim : Fin t → X → ℕ)
    (m : ℕ) (f : Fin t → X → E n × ℝ) (d : Fin t → ℕ) : Prop where
  hc : ∀ i k, IsClosed {x | dim i x ≤ k}
  hb : ∀ x j, (∑ i, dim i x) + d j ≤ m + ∑ i, d i
  hf : ∀ i, ContinuousOn (f i) {x | dim i x ≤ m}
  hu : ∀ i x, dim i x ≤ m → normSq (f i x) = 1
  hl : ∀ i x, dim i x < d i → f i x = (0, -1)

theorem Conditions.continuous {X : Type*} [TopologicalSpace X] {dim : Fin t → X → ℕ}
    {f : Fin t → X → E n × ℝ} {d : Fin t → ℕ} (D : Conditions dim m f d) :
    Continuous (prod dim m f) :=
  continuous_prod dim m f d D.hc D.hb D.hf D.hu D.hl

section Base

variable {dim : Fin t → Z → ℕ} {f : Fin t → Z → E n × ℝ} {d : Fin t → ℕ}

/-- A local product on the invariant subset is a genuine section there. -/
def make (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (D : Conditions dim m f d)
    (hd : ∀ a b z i, dim i (act hs a b z) = dim i z)
    (he : ∀ a b z i, dim i z ≤ m →
      f i (act hs a b z) = (((a⁻¹ * b).val : ℂ) • (f i z).1, (f i z).2)) :
    Sections p q (t * n) Z hs := by
  refine ⟨⟨prod dim m f, D.continuous⟩, sphere dim m f D.hu, ?_⟩
  intro a b x y h
  let z : Z := ⟨(x,y), h⟩
  exact equiv dim m f (a⁻¹ * b) z (act hs a b z) (hd a b z) (he a b z)

@[simp] theorem make_apply (D : Conditions dim m f d)
    (hd : ∀ a b z i, dim i (act hs a b z) = dim i z)
    (he : ∀ a b z i, dim i z ≤ m →
      f i (act hs a b z) = (((a⁻¹ * b).val : ℂ) • (f i z).1, (f i z).2)) (z : Z) :
    (make hs D hd he).val z = prod dim m f z := rfl

end Base

/-- The local product on the cylinder may use time-dependent dimensions.
Only its endpoint values are compared with the specified sections. -/
theorem class_eq {dim : Fin t → Z × unitInterval → ℕ}
    {f : Fin t → Z × unitInterval → E n × ℝ} {d : Fin t → ℕ}
    (F G : Sections p q (t * n) Z hs) (D : Conditions dim m f d)
    (hd : ∀ a b z s i, dim i (act hs a b z, s) = dim i (z, s))
    (he : ∀ a b z s i, dim i (z, s) ≤ m → f i (act hs a b z, s) =
      (((a⁻¹ * b).val : ℂ) • (f i (z, s)).1, (f i (z, s)).2))
    (h₀ : ∀ z, prod dim m f (z, 0) = F.val z)
    (h₁ : ∀ z, prod dim m f (z, 1) = G.val z) :
    ZerothHomotopy.mk F = ZerothHomotopy.mk G := by
  have h (a b : C p) (z : Z) (s : unitInterval) :=
    equiv dim m f (a⁻¹ * b) (z, s) (act hs a b z, s) (hd a b z s) (he a b z s)
  apply LensHom39.Hom.eq
  exact {
    V := fun z => (prod dim m f z).1
    H := fun z => (prod dim m f z).2
    hV := D.continuous.fst
    hH := D.continuous.snd
    eV := fun a b x y hz s => congrArg Prod.fst (h a b ⟨(x,y), hz⟩ s)
    eH := by
      intro a b x y hz s
      have eh := congrArg Prod.snd (h a b ⟨(x,y), hz⟩ s)
      exact eh
    start := h₀
    finish := h₁
    norm := sphere dim m f D.hu
  }

#print axioms make
#print axioms class_eq

end GrossCrossings.Directional.LensLocalPath40
