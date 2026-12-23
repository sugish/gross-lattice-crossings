import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring

/-!
# A lower bound for lattice-preserving endomorphisms

A nonzero real linear map cannot kill three independent directions. If
it preserves the lattice, its nonzero images have length at least the
first minimum. The product estimate for successive minima is an explicit
input to the last two statements.
-/

namespace GrossCrossings.Directional.ThreeHeight

open scoped Real

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {L : Submodule ℤ Space} {v : Fin 3 → Space}
    {A : Space →L[ℝ] Space} {s t w : ℝ}

/-- The frame need only be independent over the reals, even if its integer
span has index greater than one in the lattice. -/
theorem exists_nonzero_image (hi : LinearIndependent ℝ v) (hA : A ≠ 0) :
    ∃ i, A (v i) ≠ 0 := by
  by_contra! hz
  have hspan := hi.span_eq_top_of_card_eq_finrank finrank_euclideanSpace.symm
  have hker : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i
  rw [hspan] at hker
  apply hA
  exact ContinuousLinearMap.ext fun x => hker (show x ∈ (⊤ : Submodule ℝ Space) from Submodule.mem_top)

/-- Lower bound by the ratio of the first to the third minimum. -/
theorem ratio_le_norm
    (hs : ∀ x ∈ L, x ≠ 0 → s ≤ ‖x‖)
    (hv : ∀ i, v i ∈ L) (hi : LinearIndependent ℝ v)
    (hw : ∀ i, ‖v i‖ ≤ w) (hA : A ≠ 0) (hL : ∀ x ∈ L, A x ∈ L) :
    s / w ≤ ‖A‖ := by
  obtain ⟨i, hn⟩ := exists_nonzero_image hi hA
  have hw0 := (norm_pos_iff.mpr (hi.ne_zero i)).trans_le (hw i)
  apply (div_le_iff₀ hw0).mpr
  exact (hs _ (hL _ (hv i)) hn).trans (A.le_opNorm_of_le (hw i))

/-- Eliminate the third length using the product bound. -/
theorem height_le_norm
    (hs0 : 0 ≤ s) (hs : ∀ x ∈ L, x ≠ 0 → s ≤ ‖x‖)
    (hv : ∀ i, v i ∈ L) (hi : LinearIndependent ℝ v)
    (hw : ∀ i, ‖v i‖ ≤ w) (hA : A ≠ 0) (hL : ∀ x ∈ L, A x ∈ L)
    (hprod : s * t * w ≤ 6 / π) :
    π / 6 * s ^ 2 * t ≤ ‖A‖ := by
  have hw0 := (norm_pos_iff.mpr (hi.ne_zero 0)).trans_le (hw 0)
  refine le_trans ((le_div_iff₀ hw0).mpr ?_) (ratio_le_norm hs hv hi hw hA hL)
  calc
    _ = (s * t * w * π) * (s / 6) := by ring
    _ ≤ 6 * (s / 6) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ Real.pi_pos).mp hprod) (div_nonneg hs0 (by norm_num))
    _ = s := by ring

/-- In particular the first minimum alone supplies a cubic lower bound. -/
theorem cubic_le_norm
    (hs0 : 0 ≤ s) (hs : ∀ x ∈ L, x ≠ 0 → s ≤ ‖x‖)
    (hv : ∀ i, v i ∈ L) (hi : LinearIndependent ℝ v)
    (hw : ∀ i, ‖v i‖ ≤ w) (hA : A ≠ 0) (hL : ∀ x ∈ L, A x ∈ L)
    (hst : s ≤ t) (hprod : s * t * w ≤ 6 / π) :
    π / 6 * s ^ 3 ≤ ‖A‖ := by
  rw [pow_succ s 2, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hst
    (mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num)) (sq_nonneg s))).trans
      (height_le_norm hs0 hs hv hi hw hA hL hprod)

end GrossCrossings.Directional.ThreeHeight
