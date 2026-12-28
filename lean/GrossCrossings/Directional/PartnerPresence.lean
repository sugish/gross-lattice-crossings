import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite bounds for weighted partner presence

The sparse estimate uses only the actual integer counts. The dense
estimate can instead use an inner smooth test, provided it vanishes
on every empty cell. A positive total weight is needed only when
normalizing these estimates to proportions.
-/

namespace GrossCrossings.Directional.PartnerPresence

open Finset

variable {ι : Type*}

noncomputable def occupied (s : Finset ι) (n : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (if 0 < n i then 1 else 0)

noncomputable def missing (s : Finset ι) (n : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (if n i = 0 then 1 else 0)

theorem partition (s : Finset ι) (n : ι → ℕ) (w : ι → ℝ) :
    occupied s n w + missing s n w = ∑ i ∈ s, w i := by
  unfold occupied missing
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases n i <;> simp

/-- Cauchy on one grid. This estimate even allows signed weights. -/
theorem occupied_sq_le (s : Finset ι) (n : ι → ℕ) (w : ι → ℝ) :
    (occupied s n w)^2 ≤ (∑ i ∈ s, w i ^ 2) * (∑ i ∈ s, (n i : ℝ)) := by
  refine (sum_mul_sq_le_sq_mul_sq s w (fun i => if 0 < n i then 1 else 0)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun i _ => sq_nonneg (w i)))
  apply sum_le_sum
  intro i _
  cases n i with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_pos, if_true, one_pow, Nat.cast_succ]
    linarith only [Nat.cast_nonneg (α := ℝ) k]

/-- The mass of empty cells is bounded by an absolute deviation.
The observation y can be any real-valued statistic vanishing on empty
cells, including an inner smooth test for a sharp interval. -/
theorem missing_smooth (s : Finset ι) (n : ι → ℕ) (w y m : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, a ≤ m i)
    (hy : ∀ i ∈ s, n i = 0 → y i = 0) :
    a * missing s n w ≤ ∑ i ∈ s, w i * |y i - m i| := by
  unfold missing
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  by_cases h : n i = 0
  · rw [if_pos h, mul_one, hy i hi h, zero_sub, abs_neg]
    exact (hm i hi).trans (le_abs_self _)
  · rw [if_neg h, mul_zero]
    exact abs_nonneg _

theorem missing_count (s : Finset ι) (n : ι → ℕ) (w m : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, a ≤ m i) :
    a * missing s n w ≤ ∑ i ∈ s, w i * |(n i : ℝ) - m i| :=
  missing_smooth s n w (fun i => (n i : ℝ)) m a hw hm (by
    intro i _ hi
    simp [hi])

/-- Bounds on the normalized frequency together with the sparse estimate. -/
theorem sparse (s : Finset ι) (n : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : 0 < ∑ i ∈ s, w i) :
    0 ≤ occupied s n w / (∑ i ∈ s, w i) ∧
    occupied s n w / (∑ i ∈ s, w i) ≤
      Real.sqrt ((∑ i ∈ s, w i ^ 2) * (∑ i ∈ s, (n i : ℝ))) / (∑ i ∈ s, w i) := by
  constructor
  · apply div_nonneg _ ht.le
    apply sum_nonneg
    intro i hi
    apply mul_nonneg (hw i hi)
    split <;> simp
  · apply div_le_div_of_nonneg_right _ ht.le
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (occupied_sq_le s n w))

/-- A relative absolute error bound forces a high presence frequency. -/
theorem dense (s : Finset ι) (n : ι → ℕ) (w y m : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, a ≤ m i)
    (hy : ∀ i ∈ s, n i = 0 → y i = 0)
    (ha : 0 < a) (ht : 0 < ∑ i ∈ s, w i) :
    1 - (∑ i ∈ s, w i * |y i - m i|) / (a * (∑ i ∈ s, w i)) ≤
      occupied s n w / (∑ i ∈ s, w i) ∧
    occupied s n w / (∑ i ∈ s, w i) ≤ 1 := by
  have hpart := partition s n w
  constructor
  · have he : missing s n w / (∑ i ∈ s, w i) ≤
        (∑ i ∈ s, w i * |y i - m i|) / (a * (∑ i ∈ s, w i)) := by
      rw [le_div_iff₀ (mul_pos ha ht), mul_comm a, ← mul_assoc, div_mul_cancel₀ _ ht.ne',
        mul_comm]
      exact missing_smooth s n w y m a hw hm hy
    have hp : occupied s n w / (∑ i ∈ s, w i) + missing s n w / (∑ i ∈ s, w i) = 1 := by
      rw [← add_div, hpart, div_self ht.ne']
    linarith only [hp,he]
  · have hmiss : 0 ≤ missing s n w := by
      apply sum_nonneg
      intro i hi
      apply mul_nonneg (hw i hi)
      split <;> simp
    rw [div_le_iff₀ ht, one_mul]
    linarith only [hpart,hmiss]

end GrossCrossings.Directional.PartnerPresence
