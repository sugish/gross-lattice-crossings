import GrossCrossings.Directional.ThreeFrameRealization
import GrossCrossings.Directional.ThreeReduced

/-!
# Upper bounds on both successive minima under a linear deformation

Only inclusion of the image lattice is needed. The images of a minimizing
pair need not minimize in the target, and their lengths may change order.
-/

namespace GrossCrossings.Directional.ThreeMinimaBounds

open ThreeSaturation

abbrev Space := ThreeReduced.Space

variable {L M : Submodule ℤ Space} {x y x' y' : Space} {K : ℝ}

/-- A bound on the operator norm bounds both successive lengths, including ties. -/
theorem bounds (h : Frame L x y) (h' : Frame M x' y') (e : Space ≃ₗ[ℝ] Space)
    (hmap : ∀ v ∈ L, e v ∈ M) (hK : 0 ≤ K) (hnorm : ∀ v, ‖e v‖ ≤ K * ‖v‖) :
    ‖x'‖ ≤ K * ‖x‖ ∧ ‖y'‖ ≤ K * ‖y‖ := by
  have hi : LinearIndependent ℝ ![e x, e y] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b hab
    apply LinearIndependent.pair_iff.mp h.indep a b
    apply e.injective
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  refine ⟨(h'.first _ (hmap _ h.left) (hi.ne_zero 0)).trans (hnorm x), ?_⟩
  apply (ThreeFrameRealization.second_le_max h' (hmap _ h.left) (hmap _ h.right) hi).trans
  exact max_le ((hnorm x).trans (mul_le_mul_of_nonneg_left h.ordered hK)) (hnorm y)

end GrossCrossings.Directional.ThreeMinimaBounds
