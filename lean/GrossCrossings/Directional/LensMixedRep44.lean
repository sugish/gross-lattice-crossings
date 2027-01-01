import GrossCrossings.Directional.LensMixed44
import GrossCrossings.Directional.LensPairFoldClass44

/-!
# A mixed representative and its transfer branches

The time-zero slice of the contraction gives the lower-skeleton condition
for the original scalar map. Thus the transfer starts at that same map,
and every branch is related to this representative.
-/

namespace GrossCrossings.Directional.LensMixedRep44

open LensSphere31 LensProductDomain43 LensJoinDim41 LensPrimarySwap43
open LensMixed44 LensBased44 LensBinary44

variable {p N k s n : ℕ} [Fintype (C p)]
  {i : Fin n} {a : B p N k → Fin n → ℂ} {ρ : B p N k → ℝ}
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
    ∃ f : Rep p N k n s, f.val = LensMixed44.rep s ρ U a ∧
      ∃ F : C p → Rep p N k n s, (∀ i, Rel f (F i)) ∧
        (∀ i j, i ≠ j → Apart (F i) (F j)) ∧
        ∃ u : Rep p N k n s, (∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) ∧
          Rel u (base p N k n s) := by
  obtain ⟨hf,hu,hL,hR,hl,H,hH,hHu,hHR,hH0,hH1,hHl⟩ :=
    LensMixed44.mixed hsk ha hne hfin hr hp hz hU χL χR hslot hrL hrR haL haR hUL hUR
  let f : Rep p N k n s :=
    { val := LensMixed44.rep s ρ U a
      cont := hf
      unit := hu
      left := hL
      rightInv := hR
      low := fun x hx => (hH0 x).symm.trans (hHl x hx 0) }
  exact ⟨f, rfl, LensPairFoldClass44.branch hsk hd f hl H hH hHu
    (fun b x t => hHR b (x,t)) hH0 hH1 hHl⟩

#print axioms mixed

end GrossCrossings.Directional.LensMixedRep44
