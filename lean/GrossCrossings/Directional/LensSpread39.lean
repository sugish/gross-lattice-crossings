import GrossCrossings.Directional.LensPoleClass38
import GrossCrossings.Directional.LensExtend37
import GrossCrossings.Directional.LensSmooth37
import GrossCrossings.Directional.LensTilt37

/-! Extend the vector component of a path of equivariant sphere sections
and approximate it by a differentiable map with the same character. -/

namespace GrossCrossings.Directional.LensSpread39

open LensSphere31 LensPoleClass38 LensTilt37

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- The extension agrees with the original vector on the entire closed cylinder. -/
theorem extend (hc : IsClosed Z) (s : unitInterval → Sections p q n Z hs)
    (h : Continuous s) :
    ∃ W : PathBase q → E n, Continuous W ∧
      (∀ (a b : C p) x y t,
        W ((a • x,b • y),t) = ((a⁻¹*b).val : ℂ) • W ((x,y),t)) ∧
      ∀ (z : Z) t, W (z.val,t) = ((s t).val z).1 := by
  let : LocallyCompactSpace ↥Z := hc.locallyCompactSpace
  have hγ : Continuous (fun t => (s t).val) := continuous_subtype_val.comp h
  have hF : Continuous (fun z : Z × unitInterval => (s z.2).val z.1) :=
    (hγ.comp continuous_snd).eval continuous_fst
  exact LensExtend37.extend hc hs _ hF.fst
    (fun a b x y hx t => congrArg Prod.fst ((s t).property.2 a b x y hx))

/-- The approximation is defined on the whole ambient vector space. Its
equivariance holds on the full cylinder, and the error is tested on Z. -/
theorem approx_lt (hc : IsClosed Z) (s : unitInterval → Sections p q n Z hs)
    (h : Continuous s) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space q × ℝ → E n, ContDiff ℝ 1 g ∧ correct p g ∧
      ∀ (z : Z) t, dist (atTime g (z.val,t)) ((s t).val z).1 < ε := by
  obtain ⟨W,hW,eW,hZ⟩ := extend hc s h
  obtain ⟨g,hg,hclose,he⟩ := LensSmooth37.approx_lt W hW eW hε
  refine ⟨g,hg,he,fun z t => ?_⟩
  rw [← hZ]
  exact hclose (z.val,t)

#print axioms extend
#print axioms approx_lt

end GrossCrossings.Directional.LensSpread39
