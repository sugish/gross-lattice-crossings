import GrossCrossings.Directional.LensPoleClass38

/-! Componentwise equivariant homotopies represent exactly equality in
the space of path components of sections over a closed invariant subset. -/

noncomputable section

namespace GrossCrossings.Directional.LensHom39

open LensSphere31 LensPoleClass38

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- A jointly continuous equivariant sphere homotopy with prescribed ends. -/
structure Hom (f g : Sections p q n Z hs) where
  V : Z × unitInterval → E n
  H : Z × unitInterval → ℝ
  hV : Continuous V
  hH : Continuous H
  eV : ∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
    V (⟨(a • x,b • y),hs a b x y h⟩,t) = ((a⁻¹*b).val : ℂ) • V (⟨(x,y),h⟩,t)
  eH : ∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
    H (⟨(a • x,b • y),hs a b x y h⟩,t) = H (⟨(x,y),h⟩,t)
  start : ∀ x, (V (x,0), H (x,0)) = f.val x
  finish : ∀ x, (V (x,1), H (x,1)) = g.val x
  norm : ∀ z, ‖V z‖ ^ 2 + H z ^ 2 = 1

variable {f g : Sections p q n Z hs}

/-- Each time slice is a genuine equivariant section. -/
def Hom.slice (D : Hom f g) (t : unitInterval) : Sections p q n Z hs :=
  ⟨⟨fun x => (D.V (x,t), D.H (x,t)),
    (D.hV.prodMk D.hH).comp (continuous_id.prodMk continuous_const)⟩,
    fun x => D.norm (x,t),
    fun a b x y h => Prod.ext (D.eV a b x y h t) (D.eH a b x y h t)⟩

theorem Hom.continuous_slice (D : Hom f g) : Continuous D.slice := by
  have h : Continuous (fun t => (D.slice t).val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (D.hV.prodMk D.hH).comp (continuous_snd.prodMk continuous_fst)
  exact h.subtype_mk _

def Hom.toPath (D : Hom f g) : Path f g where
  toFun := D.slice
  continuous_toFun := D.continuous_slice
  source' := Subtype.ext (ContinuousMap.ext D.start)
  target' := Subtype.ext (ContinuousMap.ext D.finish)

/-- Currying into the compact-open topology does not require closedness. -/
theorem Hom.eq (D : Hom f g) :
    (ZerothHomotopy.mk f : Classes p q n Z hs) = ZerothHomotopy.mk g :=
  ZerothHomotopy.sound D.toPath

/-- Local compactness gives joint continuity of evaluation along a path. -/
def ofPath (hc : IsClosed Z) (γ : Path f g) : Hom f g := by
  let : LocallyCompactSpace ↥Z := hc.locallyCompactSpace
  have hγ : Continuous (fun t => (γ t).val) := continuous_subtype_val.comp γ.continuous
  have hF : Continuous (fun z : Z × unitInterval => (γ z.2).val z.1) :=
    (hγ.comp continuous_snd).eval continuous_fst
  refine ⟨_, _, hF.fst, hF.snd, ?_, ?_, ?_, ?_, fun z => (γ z.2).property.1 z.1⟩
  · exact fun a b x y h t => congrArg Prod.fst ((γ t).property.2 a b x y h)
  · intro a b x y h t
    have hheight := congrArg Prod.snd ((γ t).property.2 a b x y h)
    exact hheight
  · intro x
    change (γ 0).val x = f.val x
    rw [γ.source]
  · intro x
    change (γ 1).val x = g.val x
    rw [γ.target]

theorem eq_iff (hc : IsClosed Z) (f g : Sections p q n Z hs) :
    (ZerothHomotopy.mk f : Classes p q n Z hs) = ZerothHomotopy.mk g ↔
      Nonempty (Hom f g) := by
  constructor
  · intro h
    have hj : Joined f g := Quotient.exact (s := pathSetoid (Sections p q n Z hs)) h
    exact ⟨ofPath hc hj.somePath⟩
  · rintro ⟨D⟩
    exact D.eq

#print axioms Hom.eq
#print axioms eq_iff

end GrossCrossings.Directional.LensHom39
