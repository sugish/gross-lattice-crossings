import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical lifts along a signed fiber

Integer relations of the unshifted labels pair with lifted heights in half
integers when every shift is killed by two. A strict width bound makes all
short pairings zero. It suffices that the real span of the short relations
contain the hyperplane orthogonal to the sign vector.
-/

namespace GrossCrossings.Directional.SignFiberLift

variable {ι : Type*} [Fintype ι]

/-- Real coordinates of an integer relation. -/
def vec (z : ι → ℤ) : ι → ℝ := fun i => z i

/-- A half-integral change of lift in every coordinate preserves
half-integrality of the pairing with any integer relation. -/
theorem half_of_lift {x y : ι → ℝ} {z : ι → ℤ}
    (hx : ∃ j : ℤ, vec z ⬝ᵥ x = (j : ℝ))
    (hlift : ∀ i, ∃ k : ℤ, y i = x i + (k : ℝ) / 2) :
    ∃ q : ℤ, vec z ⬝ᵥ y = (q : ℝ) / 2 := by
  obtain ⟨j, hj⟩ := hx
  choose k hk using hlift
  refine ⟨2 * j + ∑ i, z i * k i, ?_⟩
  push_cast
  rw [← hj, dotProduct, dotProduct, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hk i]
  simp only [vec]
  ring

/-- The width estimate for one short relation, before using discreteness. -/
theorem abs_pair_le {z : ι → ℤ} {y : ι → ℝ} {H u s : ℝ}
    (hz : ∀ i, |(z i : ℝ)| ≤ H) (hy : ∀ i, |y i| ≤ u * s) :
    |vec z ⬝ᵥ y| ≤ (Fintype.card ι : ℝ) * H * u * s := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, H * (u * s) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hz i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hz i))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- No nonzero half integer is strictly inside the half-unit interval. -/
theorem short_zero {z : ι → ℤ} {y : ι → ℝ} {H u s : ℝ}
    (hz : ∀ i, |(z i : ℝ)| ≤ H) (hy : ∀ i, |y i| ≤ u * s)
    (hsmall : (Fintype.card ι : ℝ) * H * u * s < 1 / 2)
    (hhalf : ∃ q : ℤ, vec z ⬝ᵥ y = (q : ℝ) / 2) :
    vec z ⬝ᵥ y = 0 := by
  obtain ⟨q, hq⟩ := hhalf
  have hlt := lt_of_le_of_lt (abs_pair_le hz hy) hsmall
  rw [hq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt
  have hq0 : q = 0 := by
    by_contra hn
    have hq1 : (1 : ℤ) ≤ |q| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
    have hq2 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hq1
    linarith
  simp [hq, hq0]

/-- Vanishing extends to all real linear combinations of the relations. -/
theorem span_zero {S : Set (ι → ℤ)} {y : ι → ℝ}
    (hz : ∀ z ∈ S, vec z ⬝ᵥ y = 0) {x : ι → ℝ}
    (hx : x ∈ Submodule.span ℝ (vec '' S)) : x ⬝ᵥ y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z, hS, rfl⟩ := h
    exact hz z hS
  | zero => simp
  | add x w _ _ hx hw => rw [add_dotProduct, hx, hw, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- Test the hyperplane with the differences of signed coordinate vectors.
Only containment of the hyperplane in the span is needed. -/
theorem signed_equal {S : Set (ι → ℤ)} {n y : ι → ℝ} {H u s : ℝ}
    (hn : ∀ i, n i * n i = 1)
    (hz : ∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ H) (hy : ∀ i, |y i| ≤ u * s)
    (hsmall : (Fintype.card ι : ℝ) * H * u * s < 1 / 2)
    (hhalf : ∀ z ∈ S, ∃ q : ℤ, vec z ⬝ᵥ y = (q : ℝ) / 2)
    (hspan : ∀ x : ι → ℝ, x ⬝ᵥ n = 0 → x ∈ Submodule.span ℝ (vec '' S)) :
    ∀ i h, n i * y i = n h * y h := by
  classical
  intro i h
  have hperp : (Pi.single i (n i) - Pi.single h (n h)) ⬝ᵥ n = 0 := by
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, hn, hn, sub_self]
  have hzero := span_zero (fun z hS => short_zero (hz z hS) hy hsmall (hhalf z hS))
    (hspan _ hperp)
  rwa [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at hzero

/-- Apply the sign conclusion directly to lifts of the unshifted labels. -/
theorem signed_equal_of_lift {S : Set (ι → ℤ)} {n x y : ι → ℝ} {H u s : ℝ}
    (hn : ∀ i, n i * n i = 1)
    (hz : ∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ H) (hy : ∀ i, |y i| ≤ u * s)
    (hsmall : (Fintype.card ι : ℝ) * H * u * s < 1 / 2)
    (hx : ∀ z ∈ S, ∃ j : ℤ, vec z ⬝ᵥ x = (j : ℝ))
    (hlift : ∀ i, ∃ k : ℤ, y i = x i + (k : ℝ) / 2)
    (hspan : ∀ w : ι → ℝ, w ⬝ᵥ n = 0 → w ∈ Submodule.span ℝ (vec '' S)) :
    ∀ i h, n i * y i = n h * y h :=
  signed_equal hn hz hy hsmall (fun z hS => half_of_lift (hx z hS) hlift) hspan

end GrossCrossings.Directional.SignFiberLift
