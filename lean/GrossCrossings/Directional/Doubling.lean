import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing endpoint errors for intervals with doubling index

On interval i the reciprocal index is w i. The estimates use only
successive intervals in the partition. The upper and lower endpoint
counts may refer to different cosets when the interval index changes.
-/

namespace GrossCrossings.Directional

open Finset

def windowMain (y w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (y (i+1)-y i)*w i

def windowRight (y w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, y (i+1)*w i

private def windowLeft (y w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, y i*w i

variable {y w : ℕ → ℝ} {n : ℕ}

private theorem endpoint_diff (y w : ℕ → ℝ) (n : ℕ) :
    windowMain y w n = windowRight y w n - windowLeft y w n := by
  simp only [windowMain, windowRight, windowLeft, sub_mul, sum_sub_distrib]

/-- Pair each left endpoint after the first with the preceding right endpoint. -/
theorem doubling_upper (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, i+1 < n → 2*w (i+1) ≤ w i) :
    windowRight y w n ≤ 2*(windowMain y w n + y 0*w 0) := by
  rw [endpoint_diff]
  have bound : 2*windowLeft y w n ≤ 2*(y 0*w 0) + windowRight y w n := by
    cases n with
    | zero =>
      simp only [windowLeft, windowRight, range_zero, sum_empty]
      linarith only [mul_nonneg (hy 0) (hw 0)]
    | succ s =>
      have h : 2*(∑ i ∈ range s, y (i+1)*w (i+1)) ≤
          ∑ i ∈ range s, y (i+1)*w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hs := hd i (Nat.succ_lt_succ (mem_range.mp hi))
        linarith only [mul_le_mul_of_nonneg_left hs (hy (i+1))]
      unfold windowLeft windowRight
      rw [sum_range_succ' (fun i => y i*w i), sum_range_succ (fun i => y (i+1)*w i)]
      linarith only [h, mul_nonneg (hy (s+1)) (hw s)]
  linarith only [bound]

/-- The last reciprocal index gives a uniform lower bound on all interval weights. -/
theorem doubling_lower {s : ℕ} (hy : ∀ i, i ≤ s → y i ≤ y (i+1))
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, i < s → 2*w (i+1) ≤ w i) :
    (y (s+1)-y 0)*w s ≤ windowMain y w (s+1) := by
  have bound (i : ℕ) (hi : i ≤ s) : w s ≤ w i := by
    suffices ∀ j, i ≤ j → j ≤ s → w j ≤ w i from this s hi le_rfl
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j _ ih =>
      intro hj
      have hs : j < s := by omega
      linarith only [ih hs.le, hd j hs, hw (j+1)]
  rw [← Finset.sum_range_sub y, Finset.sum_mul, windowMain]
  apply Finset.sum_le_sum
  intro i hi
  have hs := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left (bound i hs) (sub_nonneg.mpr (hy i hs))

/-- Upper and lower counts are separate observations on each interval.
All analytic information enters through their endpoint error bounds. -/
theorem doubling_error (hi lo : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, i+1 < n → 2*w (i+1) ≤ w i)
    (hhi : ∀ i, i < n → |hi i - y (i+1)*w i| ≤ ε*(y (i+1)*w i))
    (hlo : ∀ i, i < n → |lo i - y i*w i| ≤ ε*(y i*w i)) :
    |(∑ i ∈ range n, (hi i-lo i)) - windowMain y w n| ≤
      ε*(3*windowMain y w n + 4*(y 0*w 0)) := by
  have hsum : windowRight y w n + windowLeft y w n ≤
      3*windowMain y w n + 4*(y 0*w 0) := by
    linarith only [endpoint_diff y w n, doubling_upper hy hw hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hε)
  unfold windowMain windowRight windowLeft
  rw [← sum_sub_distrib, ← sum_add_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i him
  have hi' := abs_le.mp (hhi i (mem_range.mp him))
  have lo' := abs_le.mp (hlo i (mem_range.mp him))
  apply abs_le.mpr
  constructor <;> linarith only [hi'.1,hi'.2,lo'.1,lo'.2]

end GrossCrossings.Directional
