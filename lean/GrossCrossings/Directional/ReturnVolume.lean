import GrossCrossings.Directional.ReturnVolumeSlice
import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Parity normalization of the cubic return constant (H7)

The input summands are the per-parity main terms in (H3) after the
limiting domain (H6) has been substituted. The separate analytic
estimates that justify this substitution are not assumed in the
volume and coefficient calculations.
-/

namespace GrossCrossings.Directional.ReturnVolume

open MeasureTheory Set
open scoped Real

noncomputable section

open GrossCrossings.Directional.ReturnDomain

/-- Use the integer weights of the finite counting argument, divided by two. -/
def weight (x y : Bool) : ℝ := (ReturnArithmetic.parityWeight true x y : ℝ) / 2

theorem weight_formula (x y : Bool) :
    weight x y = 3 / (1 + (if x then 1 else 0) + (if y then 1 else 0)) := by
  cases x <;> cases y <;> norm_num [weight, ReturnArithmetic.parityWeight]

theorem weight_total : (∑ x : Bool, ∑ y : Bool, weight x y) = 7 := by
  norm_num [Fintype.sum_bool, weight_formula]

/-- The coefficient before multiplication by the prime and the window scale. -/
def coefficient : ℝ := 64 * Real.sqrt 2 * π / (105 * (riemannZeta 3).re)

theorem coefficient_pos : 0 < coefficient := by
  have h3 : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  unfold coefficient
  positivity

def perParity (p s : ℝ) : ℝ :=
  2 * p * s ^ (7/2 : ℝ) * volume.real domain / (28 * (riemannZeta 3).re)

/-- The four parity contributions give exactly the constant in (H7). -/
theorem main_term (p s : ℝ) :
    (∑ x : Bool, ∑ y : Bool, weight x y * perParity p s) =
      p * s ^ (7/2 : ℝ) * coefficient := by
  simp_rw [← Finset.sum_mul]
  rw [weight_total, perParity, domain_real, coefficient]
  ring

/-- Any uniform error per parity costs at most a factor of seven. -/
theorem aggregate_error (p s ε : ℝ) (count : Bool → Bool → ℝ)
    (h : ∀ x y, |count x y - perParity p s| ≤ ε) :
    |(∑ x : Bool, ∑ y : Bool, weight x y * count x y) -
      p * s ^ (7/2 : ℝ) * coefficient| ≤ 7 * ε := by
  rw [← main_term, ← weight_total]
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  have hw : 0 ≤ weight x y := by rw [weight_formula]; positivity
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h x y) hw

end

end GrossCrossings.Directional.ReturnVolume
