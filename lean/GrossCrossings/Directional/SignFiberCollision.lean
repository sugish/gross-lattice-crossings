import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling signs with and without replacement in a fixed fiber

Here X is the number of successes among D labels, so the success fraction
in the horizontal arc test is X / D. The finite average uses arbitrary
probability weights. The arc moment estimates themselves are inputs.
-/

namespace GrossCrossings.Directional.SignFiberCollision

open Finset

/-- The exact falling-factorial correction loses at most one pair collision
probability per pair of draws, including when there are fewer than r hits. -/
theorem collision {X D : ℕ} (hD : 0 < D) (hX : X ≤ D) (r : ℕ) :
    0 ≤ ((X : ℝ) / D) ^ r - (X.descFactorial r : ℝ) / (D : ℝ) ^ r ∧
    ((X : ℝ) / D) ^ r - (X.descFactorial r : ℝ) / (D : ℝ) ^ r ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * D) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hx : (X : ℝ) / D ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast hX)
  have lower (i : ℕ) : (X.descFactorial i : ℝ) / (D : ℝ) ^ i ≤ ((X : ℝ) / D) ^ i := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast X.descFactorial_le_pow i) (by positivity)
  refine ⟨sub_nonneg.mpr (lower r), ?_⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hf := (lower r).trans (pow_le_one₀ (by positivity) hx)
    have hstep : (X : ℝ) / D - ((X - r : ℕ) : ℝ) / D ≤ (r : ℝ) / D := by
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hd.le
      rw [sub_le_iff_le_add]
      exact_mod_cast (show X ≤ r + (X - r) by omega)
    have hu := mul_le_mul_of_nonneg_left hf (show 0 ≤ (r : ℝ) / D by positivity)
    have hc := (mul_le_mul_of_nonneg_right hstep
      (show 0 ≤ (X.descFactorial r : ℝ) / (D : ℝ) ^ r by positivity)).trans hu
    have ha := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (lower r))
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ' ((X : ℝ) / D),
      pow_succ' (D : ℝ), mul_div_mul_comm, Nat.cast_succ]
    calc
      _ ≤ (r : ℝ) * ((r : ℝ) - 1) / (2 * D) + (r : ℝ) / D := by
        linarith only [ih, hc, ha]
      _ = _ := by ring

/-- Powers are r-Lipschitz on the unit interval. -/
theorem power_difference {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (r : ℕ) :
    |x ^ r - y ^ r| ≤ (r : ℝ) * |x - y| := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ,
      show x * x ^ r - y * y ^ r = x * (x ^ r - y ^ r) + (x - y) * y ^ r by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (pow_nonneg hy r), add_mul,
      one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hx').trans ih)
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy hy'))

variable {ι : Type*}

/-- One-sided first and second moment bounds control the mean absolute error. -/
theorem mean_absolute (s : Finset ι) (p x : ι → ℝ) {ℓ ε₁ ε₂ : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) (hℓ : 0 ≤ ℓ)
    (h₁ : ℓ - ε₁ ≤ ∑ i ∈ s, p i * x i)
    (h₂ : ∑ i ∈ s, p i * x i ^ 2 ≤ ℓ ^ 2 + ε₂) :
    ∑ i ∈ s, p i * |x i - ℓ| ≤ Real.sqrt (ε₂ + 2 * ℓ * ε₁) := by
  have hcs : (∑ i ∈ s, p i * |x i - ℓ|) ^ 2 ≤
      (∑ i ∈ s, p i) * ∑ i ∈ s, p i * (x i - ℓ) ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hp
      (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) ?_
    intro i _
    rw [mul_pow, sq_abs]
    exact le_of_eq (by ring)
  rw [hs, one_mul] at hcs
  apply Real.le_sqrt_of_sq_le
  refine hcs.trans ?_
  calc
    _ = (∑ i ∈ s, p i * x i ^ 2) - 2 * ℓ * (∑ i ∈ s, p i * x i) +
        ℓ ^ 2 * (∑ i ∈ s, p i) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [hs]
      linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hℓ]

/-- Horizontal concentration for a finite probability space. The left hand side
uses all ordered draws in the denominator and distinct passing labels above. -/
theorem mean_distinct (s : Finset ι) (p : ι → ℝ) (X : ι → ℕ) {D : ℕ}
    (hD : 0 < D) (hX : ∀ i ∈ s, X i ≤ D)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    {ℓ ε₁ ε₂ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (h₁ : ℓ - ε₁ ≤ ∑ i ∈ s, p i * ((X i : ℝ) / D))
    (h₂ : ∑ i ∈ s, p i * ((X i : ℝ) / D) ^ 2 ≤ ℓ ^ 2 + ε₂) (r : ℕ) :
    |(∑ i ∈ s, p i * (((X i).descFactorial r : ℝ) / (D : ℝ) ^ r)) - ℓ ^ r| ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * D) + (r : ℝ) * Real.sqrt (ε₂ + 2 * ℓ * ε₁) := by
  let x (i : ι) := (X i : ℝ) / D
  let f (i : ι) := ((X i).descFactorial r : ℝ) / (D : ℝ) ^ r
  let b := (r : ℝ) * ((r : ℝ) - 1) / (2 * D)
  have hmean := mean_absolute s p x hp hs hℓ h₁ h₂
  have hi (i : ι) (his : i ∈ s) : |f i - ℓ ^ r| ≤ b + (r : ℝ) * |x i - ℓ| := by
    have hc := collision hD (hX i his) r
    have hx : x i ≤ 1 :=
      (div_le_one (by exact_mod_cast hD : (0 : ℝ) < D)).mpr (by exact_mod_cast hX i his)
    refine (abs_sub_le _ (x i ^ r) _).trans (add_le_add ?_
      (power_difference (by unfold x; positivity) hx hℓ hℓ' r))
    rw [abs_sub_comm, abs_of_nonneg hc.1]
    exact hc.2
  calc
    _ = |∑ i ∈ s, p i * (f i - ℓ ^ r)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, f]
    _ ≤ ∑ i ∈ s, p i * (b + (r : ℝ) * |x i - ℓ|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi' => ?_)
      rw [abs_mul, abs_of_nonneg (hp i hi')]
      exact mul_le_mul_of_nonneg_left (hi i hi') (hp i hi')
    _ = b + (r : ℝ) * ∑ i ∈ s, p i * |x i - ℓ| := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]
      rw [mul_sum]
      exact congrArg (b + ·) (sum_congr rfl fun i _ => by ring)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean (by positivity))

end GrossCrossings.Directional.SignFiberCollision
