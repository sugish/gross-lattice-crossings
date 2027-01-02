import GrossCrossings.Directional.LensConeEmbed59
import GrossCrossings.Directional.LensConeSurj59

/-! # Image of the radial disk coordinates

Over a pair of projective points the two tensor factors have
independent complex multipliers in the closed unit disk.
The argument chooses phases only for a single point at a time.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31
open scoped ComplexConjugate

def fiberCoordinates (p : ℕ) {n : ℕ} (x y : S n) (η ζ : ℂ) : Coordinates p n :=
  ((‖η‖, ‖ζ‖),
    (fun i j => (x.val i * conj (x.val j), y.val i * conj (y.val j))),
    (fun σ => (η * ∏ i : Fin p, x.val (σ i), ζ * ∏ i : Fin p, y.val (σ i))))

theorem image_iff (p n : ℕ) [NeZero p] (w : Coordinates p n) :
    w ∈ Set.range (coordinates p n) ↔
      ∃ (x y : S n) (η ζ : ℂ), ‖η‖ ≤ 1 ∧ ‖ζ‖ ≤ 1 ∧ w = fiberCoordinates p x y η ζ := by
  constructor
  · rintro ⟨u, rfl⟩
    induction u using Quot.inductionOn with
    | _ z =>
      obtain ⟨r, s, x, y⟩ := z
      have hr : ‖(r.val : ℂ)‖ = r.val := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.property.1]
      have hs : ‖(s.val : ℂ)‖ = s.val := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1]
      refine ⟨x, y, r.val, s.val, hr.le.trans r.property.2, hs.le.trans s.property.2, ?_⟩
      unfold fiberCoordinates
      rw [hr, hs]
      rfl
  · rintro ⟨x, y, η, ζ, hη, hζ, rfl⟩
    obtain ⟨x', hx, hη'⟩ := realize p η hη x
    obtain ⟨y', hy, hζ'⟩ := realize p ζ hζ y
    let r : unitInterval := ⟨‖η‖, norm_nonneg _, hη⟩
    let s : unitInterval := ⟨‖ζ‖, norm_nonneg _, hζ⟩
    refine ⟨Quot.mk (baseRel p) (r,s,x',y'), Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · exact funext fun i => funext fun j => Prod.ext (hx i j) (hy i j)
    · exact funext fun σ => Prod.ext (hη' σ) (hζ' σ)

#print axioms image_iff

end GrossCrossings.Directional.LensCone59
