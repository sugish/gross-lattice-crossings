import GrossCrossings.Directional.FullDFTGrid
import GrossCrossings.Directional.PartnerSieveBounds
import GrossCrossings.Directional.SourceMassFibres

/-!
# The full rectangle of source blocks

Every block with the given determinant is present, with one label for
each vector in the chosen support. Flattening the block does not change
the multiplicity. The result is in the normalization of the source
input to PartnerSourceTransfer.coprime_discrepancy.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset Filter ReturnArithmetic PartnerSieve
open CriticalEnergy (Label)
open CriticalEnergy.Tail (Block block vector)
open SourceMass (fibre flatten)
open CriticalDensity (detAbs)

theorem mult_eq (Ω : Rect) (R : ℝ) (D : ℕ) :
    (fibre (Ω.blocks R) D).card = Ω.mult R D := by
  have hf : Function.Injective flatten :=
    (show Function.LeftInverse SourceMass.unflatten flatten from fun _ => rfl).injective
  exact card_image_of_injective _ hf

def gridSet (Ω : Rect) (V : ℝ → Finset Vec) (R : ℝ) (D : ℕ) : Finset Label :=
  labels (fibre (Ω.blocks R) D) (V R)

def gridSample (φ : Plane → ℝ) (ρ : Parity) (R : ℝ) (_D : ℕ) (r : Label) : ℝ :=
  sample φ ρ (width R) (vector r)

/-- The grouped weight W(D,j) for all blocks of one rectangle. -/
def gridWeight (Ω : Rect) (V : ℝ → Finset Vec) (φ : Plane → ℝ)
    (ρ : Parity) (R : ℝ) : ℕ → ℕ → ℝ :=
  SourceMass.weight (gridSet Ω V R) (gridSample φ ρ R)

variable {φ : Plane → ℝ} {C ε : ℝ}

/-- The input concerns a single primitive block, before summing over all
blocks of fixed determinant. Only the support V of the original test,
not the enlarged support of any of its differences, is required. -/
theorem rect_fourth (Ω : Rect)
    (hb : ∀ᶠ R : ℝ in atTop, ∀ {D : ℕ} [NeZero D] (ho : Odd D) {a b u : ℤ},
      minor a b u = D → BlockUnit.Primitive a b u → R/2 ≤ (a:ℝ) →
      SmallBlock a b u (2*R) → R^2/2 ≤ (D:ℝ) → ∀ ρ : Parity,
      (∑ j : (ZMod D)ˣ, ‖source φ ρ (width R) a b u ho j‖^4) * (D:ℝ) ≤
        (C * R ^ ε * PartnerScale.h R)^2) :
    ∀ᶠ R : ℝ in atTop, ∀ (ρ : Parity) (V : Finset Vec)
      (S : ℕ → Finset Label) (w : ℕ → Label → ℝ),
      (∀ D ∈ Ω.support R, ∀ r,
        r ∈ S D ↔ block r ∈ fibre (Ω.blocks R) D ∧ vector r ∈ V) →
      (∀ D ∈ Ω.support R, ∀ r ∈ S D, w D r = sample φ ρ (width R) (vector r)) →
      (∀ v ∉ V, sample φ ρ (width R) v = 0) →
      ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, SourceMass.weight S w D j.val ^ 2) / (D : ℝ) ≤
          (C * R ^ ε * PartnerScale.h R * (Ω.mult R D : ℝ)^2)^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), Ω.signed_bounds, hb] with R hr hrect hsingle
  intro ρ V S w hS hw hV D hD _
  have ho : Odd D := Nat.not_even_iff_odd.mp
    (fun h => Ω.support_odd hD (even_iff_two_dvd.mp h))
  rw [← mult_eq]
  apply grid_fourth S w _ V φ ρ (width R) ho (hS D hD) (hw D hD) hV
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨ha,hb,hu,hm,hl,_⟩ := hrect x hx
  rw [hd] at hm hl
  have hs : SmallBlock x.1.1 x.1.2 x.2 (2*R) := by
    refine ⟨?_,?_,hu.trans (by linarith)⟩
    · rw [abs_of_nonneg (by linarith [ha.1] : 0 ≤ (x.1.1:ℝ))]
      exact ha.2
    · rw [abs_of_nonneg (by linarith [hb.1] : 0 ≤ (x.1.2:ℝ))]
      exact hb.2
  exact hsingle ho hm (mem_filter.mp hx).2 ha.1 hs hl ρ

theorem grid_weight_bound (Ω : Rect) (V : ℝ → Finset Vec) (ρ : Parity)
    (hV : ∀ᶠ R in atTop, ∀ v ∉ V R, sample φ ρ (width R) v = 0)
    (hb : ∀ᶠ R : ℝ in atTop, ∀ {D : ℕ} [NeZero D] (ho : Odd D) {a b u : ℤ},
      minor a b u = D → BlockUnit.Primitive a b u → R/2 ≤ (a:ℝ) →
      SmallBlock a b u (2*R) → R^2/2 ≤ (D:ℝ) → ∀ ρ : Parity,
      (∑ j : (ZMod D)ˣ, ‖source φ ρ (width R) a b u ho j‖^4) * (D:ℝ) ≤
        (C * R ^ ε * PartnerScale.h R)^2) :
    ∀ᶠ R : ℝ in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
      (∑ j : ZMod D, gridWeight Ω V φ ρ R D j.val ^ 2) / (D : ℝ) ≤
        (C * R ^ ε * PartnerScale.h R * (Ω.mult R D : ℝ)^2)^2 := by
  filter_upwards [rect_fourth Ω hb,hV] with R h hv
  exact h ρ (V R) (gridSet Ω V R) (gridSample φ ρ R)
    (fun _ _ r => mem_labels r) (fun _ _ _ _ => rfl) hv

end GrossCrossings.Directional.FullDFT
