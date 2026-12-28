import GrossCrossings.Directional.FullDFTSupport
import GrossCrossings.Directional.FullEnergyScale

/-!
# The smooth source satisfies the normalized grid bound

For every positive exponent the constant precedes the choice of scale
and determinant. The general form allows any exact finite support.
The second form chooses supports using compactness alone.
-/

namespace GrossCrossings.Directional.FullDFT

open Filter Finset PartnerSieve
open scoped ContDiff

variable {φ : Plane → ℝ} {ε : ℝ}

/-- The mean square on the whole numerator grid, with multiplicity taken
before the norm and with the source zero on nonunits. -/
theorem source_grid (Ω : Rect) (V : ℝ → Finset Vec) (ρ : Parity)
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (hV : ∀ᶠ R in atTop, ∀ v ∉ V R, sample φ ρ (width R) v = 0) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
      (∑ j : ZMod D, gridWeight Ω V φ ρ R D j.val ^ 2) / (D : ℝ) ≤
        (C * R ^ ε * PartnerScale.h R * (Ω.mult R D : ℝ)^2)^2 := by
  obtain ⟨C,hC,h⟩ := FullEnergyScale.source_bound hc hs hε
  exact ⟨C,hC,grid_weight_bound Ω V ρ hV h⟩

/-- One choice of support works at all parities and all exponents.
The support is chosen before the moment estimate, without looking at
the unit numerators or discarding any of the original weights. -/
theorem source_grid_exists (Ω : Rect) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∃ (K : ℝ) (V : ℝ → Finset Vec), 0 < K ∧
      (∀ᶠ R in atTop, (∀ ρ : Parity, ∀ v ∉ V R, sample φ ρ (width R) v = 0) ∧
        (∀ v ∈ V R, height v ≤ K * width R) ∧
        ((V R).card : ℝ) ≤ (2*K+1)^2 * width R ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R : ℝ in atTop, ∀ ρ : Parity, ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, gridWeight Ω V φ ρ R D j.val ^ 2) / (D : ℝ) ≤
          (C * R ^ ε * PartnerScale.h R * (Ω.mult R D : ℝ)^2)^2 := by
  obtain ⟨K,V,hK,hV⟩ := support_exists hc
  refine ⟨K,V,hK,hV,fun ε hε => ?_⟩
  obtain ⟨C,hC,h⟩ := FullEnergyScale.source_bound hc hs hε
  refine ⟨C,hC,?_⟩
  filter_upwards [rect_fourth Ω h,hV] with R hgrid hv
  exact fun ρ => hgrid ρ (V R) (gridSet Ω V R) (gridSample φ ρ R)
    (fun _ _ r => mem_labels r) (fun _ _ _ _ => rfl) (hv.1 ρ)

end GrossCrossings.Directional.FullDFT
