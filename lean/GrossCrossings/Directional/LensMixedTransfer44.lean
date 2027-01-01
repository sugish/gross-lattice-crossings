import GrossCrossings.Directional.LensMixed44
import GrossCrossings.Directional.LensPairTop44

/-! # Relative transfer for a mixed primary representative

The invariant starting map determines a branch for each root of unity.
The endpoints have disjoint supports and their fold contracts through
invariant sphere-valued maps, relative to the lower skeleton.
-/

namespace GrossCrossings.Directional.LensMixedTransfer44

open LensSphere31 LensNormalize39 LensProductDomain43 LensJoinDim41
open LensPrimarySwap43 LensPrimaryNull43 LensMixed44

variable {p N k s n : ℕ} [Fintype (C p)]
  {i : Fin n} {a : B p N k → Fin n → ℂ} {ρ : B p N k → ℝ}
  {U : Frame (lower p N k s) n}

theorem transfer (hsk : s < k) (hd : k+3 < 4*n) (ha : Continuous a)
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
    let f := rep s ρ U a
    ∃ T : C p → B p N k × unitInterval → E n × ℝ,
      (∀ i, Continuous (T i)) ∧ (∀ i z, normSq (T i z) = 1) ∧
      (∀ i (a : C p) x t, T i (a • x,t) = T i (x,t)) ∧
      (∀ i b x t, T i (right b x,t) = T i (x,t)) ∧
      (∀ i x, T i (x,0) = f x) ∧
      (∀ i x, f x = (0,-1) → ∀ t, T i (x,t) = (0,-1)) ∧
      (∀ i j, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) ∧
      ∃ L : B p N k × unitInterval → E n × ℝ, Continuous L ∧
        (∀ z, normSq (L z) = 1) ∧
        (∀ (a : C p) x t, L (a • x,t) = L (x,t)) ∧
        (∀ b x t, L (right b x,t) = L (x,t)) ∧
        (∀ x, L (x,0) = (0,-1) + ∑ i, (T i (x,1) - (0,-1))) ∧
        (∀ x, L (x,1) = (0,-1)) ∧
        ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, L (x,t) = (0,-1) := by
  obtain ⟨hf,hu,hL,hR,hl,H,hH,hHu,hHR,hH0,hH1,hHl⟩ :=
    LensMixed44.mixed hsk ha hne hfin hr hp hz hU χL χR hslot hrL hrR haL haR hUL hUR
  exact LensPairTop44.transfer hsk hd (rep s ρ U a) hf hu hL hR hl H hH hHu
    (fun b x t => hHR b (x,t)) hH0 hH1 hHl

#print axioms transfer

end GrossCrossings.Directional.LensMixedTransfer44
