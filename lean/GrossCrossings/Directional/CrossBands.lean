import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from maximal interval errors to two fixed rows

Finite steps in cross-bdh.md. The bounds for the Poisson moments, the
size of the exceptional input mass and the dyadic estimates are inputs.
The functions in these finite inequalities are real-valued.
-/

open Finset

namespace GrossCrossings.Directional.CrossBands
noncomputable section

variable {ι κ ν : Type*}

/-- A small amount of deleted mass can be controlled in mean square
using the original error in the full interval. -/
theorem deleted_mass (I : Finset ι) (n e : ι → ℝ) (a : ℝ)
    (hn : ∀ i ∈ I, 0 ≤ n i) (h : ∀ i ∈ I, n i ≤ a + e i) :
    ∑ i ∈ I, n i ^ 2 ≤ 2 * a * ∑ i ∈ I, n i + ∑ i ∈ I, e i ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  nlinarith only [mul_le_mul_of_nonneg_left (h i hi) (hn i hi), sq_nonneg (n i - e i)]

/-- Include the terminal value so that a constant weight is allowed. -/
def variation (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  |w n| + ∑ k ∈ range n, |w k - w (k+1)|

private theorem abel (w a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, w i * a i =
      w n * (∑ i ∈ range n, a i) +
      ∑ k ∈ range n, (w k - w (k+1)) * ∑ i ∈ range (k+1), a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, sum_range_succ]
    ring

/-- An arbitrary weight on a prefix costs at most its variation.
The terminal value can be chosen freely. -/
theorem variation_bound (w a : ℕ → ℝ) (n : ℕ) {E : ℝ}
    (h : ∀ k ≤ n, |∑ i ∈ range k, a i| ≤ E) :
    |∑ i ∈ range n, w i * a i| ≤ variation w n * E := by
  rw [abel, variation, add_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h _ le_rfl) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hk)) (abs_nonneg _)

/-- Weighted Cauchy before summation by the product u*d. The outer
parameter can prescribe a different set of divisors at each u. -/
theorem dilated (I : Finset ℕ) (D : ℕ → Finset ℕ) (e : ℕ → ℝ) {H : ℝ}
    (hd : ∀ u ∈ I, ∀ d ∈ D u, 0 < (d : ℝ))
    (hh : ∀ u ∈ I, ∑ d ∈ D u, (d : ℝ)⁻¹ ≤ H) :
    ∑ u ∈ I, (∑ d ∈ D u, e (u*d))^2 ≤
      H * ∑ u ∈ I, ∑ d ∈ D u, (d : ℝ) * e (u*d)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hn : ∀ d ∈ D u, 0 ≤ (d : ℝ) * e (u*d)^2 :=
    fun d _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh u hu) (sum_nonneg hn))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun d _ => by positivity) hn ?_
  intro d h
  rw [← mul_assoc, inv_mul_cancel₀ (hd u hu d h).ne', one_mul]

/-- The two input norms can be supplied from separate rows. -/
theorem cross (I : Finset ι) (J : Finset κ) (D F : ι → κ → ℝ)
    (e : ι → ℝ) {E S : ℝ} (hE : 0 ≤ E) (hS : 0 ≤ S)
    (he : ∑ u ∈ I, e u ^ 2 ≤ E^2)
    (hs : ∑ u ∈ I, (∑ j ∈ J, |D u j|)^2 ≤ S^2)
    (h : ∀ u ∈ I, ∀ j ∈ J, |F u j| ≤ e u) :
    ∑ u ∈ I, ∑ j ∈ J, |D u j| * |F u j| ≤ E*S := by
  calc
    _ ≤ ∑ u ∈ I, e u * ∑ j ∈ J, |D u j| := by
      refine sum_le_sum fun u hu => ?_
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (h u hu j hj) (abs_nonneg _)
    _ ≤ E*S := by
      have hsq := (sum_mul_sq_le_sq_mul_sq I e (fun u => ∑ j ∈ J, |D u j|)).trans
        (mul_le_mul he hs (by positivity) (by positivity))
      nlinarith only [hsq, mul_nonneg hE hS]

/-- The weight can vary with the shared index and the other column. -/
theorem varying_cross (I : Finset ι) (J : Finset κ) (D : ι → κ → ℝ)
    (a : ι → ℕ → ℝ) (w : ι → κ → ℕ → ℝ) (n : ℕ)
    (e : ι → ℝ) {E S : ℝ} (hE : 0 ≤ E) (hS : 0 ≤ S)
    (he : ∑ u ∈ I, e u ^ 2 ≤ E^2)
    (hs : ∑ u ∈ I, (∑ j ∈ J, |D u j|)^2 ≤ S^2)
    (hp : ∀ u ∈ I, ∀ k ≤ n, |∑ i ∈ range k, a u i| ≤ e u)
    (hw : ∀ u ∈ I, ∀ j ∈ J, variation (w u j) n ≤ 1) :
    ∑ u ∈ I, ∑ j ∈ J, |D u j| * |∑ i ∈ range n, w u j i * a u i| ≤ E*S := by
  refine cross I J D (fun u j => ∑ i ∈ range n, w u j i * a u i)
    e hE hS he hs ?_
  intro u hu j hj
  have hu' := (abs_nonneg _).trans (hp u hu n le_rfl)
  exact (variation_bound _ _ _ (hp u hu)).trans
    (mul_le_of_le_one_left hu' (hw u hu j hj))

/-- On each chosen band, positivity controls the absolute error
by the signed error and twice the comparison mass. -/
theorem band (K : Finset ν) (A B : ν → ℝ) {Z b : ℝ}
    (hb : 0 ≤ b) (hk : (K.card : ℝ) ≤ Z)
    (ha : ∀ i ∈ K, 0 ≤ A i) (hc : ∀ i ∈ K, 0 ≤ B i ∧ B i ≤ b) :
    ∑ i ∈ K, |A i - B i| ≤ |∑ i ∈ K, (A i - B i)| + 2 * Z * b := by
  have hb' : ∑ i ∈ K, B i ≤ Z * b := by
    have t := sum_le_sum (s := K) (f := B) (g := fun _ => b)
      fun i hi => (hc i hi).2
    rw [sum_const, nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right hk hb)
  calc
    _ ≤ ∑ i ∈ K, ((A i - B i) + 2 * B i) := by
      refine sum_le_sum fun i hi => ?_
      exact abs_le.mpr ⟨by linarith [ha i hi], by linarith [(hc i hi).1]⟩
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith only [hb', le_abs_self (∑ i ∈ K, (A i - B i))]

/-- A moving band is chosen separately for each (u,j). The maximum
over allowed intervals and the size of the second row enter by
their squared norms. -/
theorem moving_bands (I : Finset ι) (J : Finset κ) (K : ι → κ → Finset ν)
    (A B : ι → ν → ℝ) (D : ι → κ → ℝ) (e : ι → ℝ)
    {E S Z b : ℝ} (hE : 0 ≤ E) (hS : 0 ≤ S) (hb : 0 ≤ b)
    (he : ∑ u ∈ I, e u ^ 2 ≤ E^2)
    (hs : ∑ u ∈ I, (∑ j ∈ J, |D u j|)^2 ≤ S^2)
    (hk : ∀ u ∈ I, ∀ j ∈ J, ((K u j).card : ℝ) ≤ Z)
    (ha : ∀ u ∈ I, ∀ i, 0 ≤ A u i)
    (hc : ∀ u ∈ I, ∀ i, 0 ≤ B u i ∧ B u i ≤ b)
    (hp : ∀ u ∈ I, ∀ j ∈ J, |∑ i ∈ K u j, (A u i - B u i)| ≤ e u) :
    ∑ u ∈ I, ∑ j ∈ J, |D u j| * (∑ i ∈ K u j, |A u i - B u i|) ≤
      E*S + 2 * Z * b * (∑ u ∈ I, ∑ j ∈ J, |D u j|) := by
  have h := cross I J D (fun u j => ∑ i ∈ K u j, (A u i - B u i)) e hE hS he hs hp
  refine le_trans ?_ (add_le_add_left h (2 * Z * b * ∑ u ∈ I, ∑ j ∈ J, |D u j|))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm (2 * Z * b), ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (band (K u j) (A u) (B u) hb (hk u hu j hj)
      (fun i _ => ha u hu i) (fun i _ => hc u hu i)) (abs_nonneg _)

end
end GrossCrossings.Directional.CrossBands
