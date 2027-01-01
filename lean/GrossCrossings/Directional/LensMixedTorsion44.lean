import GrossCrossings.Directional.LensAddition44
import GrossCrossings.Directional.LensMixedRep44
import GrossCrossings.Directional.LensCancel40

/-! # Torsion for mixed classes on the primary skeleton

No coherent choice of homotopies between different subsets is assumed.
Equality of their classes within a layer is a separate input to cancellation.
-/

namespace GrossCrossings.Directional.LensMixedTorsion44

open LensSphere31 LensProductDomain43 LensJoinDim41 LensPrimarySwap43
open LensMixed44 LensBased44 LensBinary44 LensAddition44

variable {p N k s n : ℕ} [Fintype (C p)] [NeZero p]

theorem vanish (hd : k+1 < 4*n) (f : Rep p N k n s)
    (h : ∃ F : C p → Rep p N k n s, (∀ i, Rel f (F i)) ∧
        (∀ i j, i ≠ j → Apart (F i) (F j)) ∧
        ∃ u : Rep p N k n s, (∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) ∧
          Rel u (base p N k n s)) :
    letI := addition p N k n s hd
    p • cls f = 0 := by
  obtain ⟨F,hF,hap,u,hu,hg⟩ := h
  exact (copies hd F hF hap u hu hg).symm.trans
    (LensClassSum44.cls_base (laws p N k n s hd))

variable {i : Fin n} {a : B p N k → Fin n → ℂ} {ρ : B p N k → ℝ}
  {U : Frame (lower p N k s) n}

theorem mixed (hsk : s < k) (hd : k+3 < 4*n) (ha : Continuous a)
    (hne : ∀ x, dim x.val.1.val + dim x.val.2.val < k → a x ≠ 0)
    (hfin : {x | x ∈ lower p N k s ∧ ∀ j, j ≠ i → a x j = 0}.Finite)
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ lower p N k s)
    (hU : Continuous (fun z : ↥((lower p N k s)ᶜ : Set (B p N k)) × E n => U z.1 z.2))
    (χL χR : C p → Fin n → ℂ) (hslot : ∀ g, χR g i = 1)
    (hrL : ∀ (g : C p) x, ρ (g • x) = ρ x) (hrR : ∀ g x, ρ (right g x) = ρ x)
    (haL : ∀ (g : C p) x j, a (g • x) j = χL g j * a x j)
    (haR : ∀ g x j, a (right g x) j = χR g j * a x j)
    (hUL : ∀ g, Cancels U (fun x => g • x) (χL g))
    (hUR : ∀ g, Cancels U (right g) (χR g)) :
    letI := addition p N k n s (by omega)
    ∃ f : Rep p N k n s, f.val = LensMixed44.rep s ρ U a ∧ p • cls f = 0 := by
  obtain ⟨f,hf,h⟩ := LensMixedRep44.mixed hsk hd ha hne hfin hr hp hz hU
    χL χR hslot hrL hrR haL haR hUL hUR
  exact ⟨f,hf,vanish (by omega) f h⟩

/-- In a prime-power expansion one branch certificate per intermediate
cardinality suffices, provided all terms in that layer have its class. -/
theorem cancel {b : ℕ} (hp : p.Prime) (hn : n = p^b) (hd : k+1 < 4*n)
    (F : Finset (Fin n) → Cl p N k n s)
    (h : ∀ j, 0 < j → j < n → ∃ f : Rep p N k n s,
      (∀ I : Finset (Fin n), I.card = j → F I = cls f) ∧
      ∃ T : C p → Rep p N k n s, (∀ i, Rel f (T i)) ∧
        (∀ i l, i ≠ l → Apart (T i) (T l)) ∧
        ∃ u : Rep p N k n s, (∀ x, u.val x = (0,-1) + ∑ i, ((T i).val x - (0,-1))) ∧
          Rel u (base p N k n s)) :
    letI := addition p N k n s hd
    (∑ I, F I) = F Finset.univ + F ∅ := by
  let _ := addition p N k n s hd
  apply LensCancel40.cancel hp hn F
  · intro I J h₁ h₂ h₃
    obtain ⟨f,hf,_⟩ := h _ h₁ h₂
    exact (hf I rfl).trans (hf J h₃.symm).symm
  · intro I h₁ h₂
    obtain ⟨f,hf,hg⟩ := h _ h₁ h₂
    rw [hf I rfl]
    exact vanish hd f hg

#print axioms vanish
#print axioms mixed
#print axioms cancel

end GrossCrossings.Directional.LensMixedTorsion44
