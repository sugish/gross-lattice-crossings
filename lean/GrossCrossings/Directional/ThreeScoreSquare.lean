import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding a squared normalized score by the next factorial score

The normalization uses a positive denominator for orders up to M.
A score below 2R is bounded by an ordinary power. On the remaining
scores, the extra factor at order R+1 controls another copy of order R.
-/

namespace GrossCrossings.Directional.ThreeScoreSquare

noncomputable section

def Z (M y r : ℕ) : ℝ := (y.descFactorial r : ℝ) / M.descFactorial r

variable {M y r s R k : ℕ}

theorem denominator_pos (hr : r ≤ M) : 0 < (M.descFactorial r : ℝ) := by
  exact_mod_cast Nat.descFactorial_pos.mpr hr

theorem nonneg (M y r : ℕ) : 0 ≤ Z M y r :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem perfect (hr : r ≤ M) : Z M M r = 1 :=
  div_self (denominator_pos hr).ne'

theorem le_one (hy : y ≤ M) (hr : r ≤ M) : Z M y r ≤ 1 := by
  unfold Z
  rw [div_le_iff₀ (denominator_pos hr), one_mul]
  exact Nat.cast_le.mpr (Nat.descFactorial_le r hy)

theorem succ (M y r : ℕ) :
    Z M y (r+1) = ((y - r : ℕ) : ℝ) / (M - r : ℕ) * Z M y r := by
  unfold Z
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm]

theorem antitone (hy : y ≤ M) (hrs : r ≤ s) (hs : s ≤ M) :
    Z M y s ≤ Z M y r := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    have hp : 0 < ((M - s : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < M - s by omega)
    have h : ((y - s : ℕ) : ℝ) / (M - s : ℕ) ≤ 1 := by
      rw [div_le_iff₀ hp, one_mul]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_right hy s)
    rw [succ]
    exact (mul_le_of_le_one_left (nonneg M y s) h).trans (ih (by omega))

theorem le_fraction (hy : y ≤ M) (hr : 1 ≤ r) (hm : r ≤ M) :
    Z M y r ≤ (y : ℝ) / M := by
  simpa [Z] using antitone hy hr hm

theorem ratio_le (hy : y ≤ M) (hr : r < M) :
    ((y - r : ℕ) : ℝ) / (M - r : ℕ) ≤ (y : ℝ) / M := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hp' : 0 < ((M-r : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hr)
  rw [div_le_div_iff₀ hp' hp]
  by_cases h : r ≤ y
  · rw [Nat.cast_sub h, Nat.cast_sub hr.le]
    have hle : (y : ℝ) ≤ M := Nat.cast_le.mpr hy
    nlinarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) r)]
  · rw [Nat.sub_eq_zero_of_le (by omega : y ≤ r), Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) hp'.le

theorem le_power (hy : y ≤ M) (hr : r ≤ M) :
    Z M y r ≤ ((y : ℝ) / M)^r := by
  induction r with
  | zero => simp [Z]
  | succ r ih =>
    rw [succ, pow_succ']
    exact mul_le_mul (ratio_le hy hr) (ih (by omega)) (nonneg M y r) (by positivity)

theorem ratio_ge (hR : 1 ≤ R) (hM : 2 * R ≤ M) (hy : 2 * R ≤ y) :
    (y : ℝ) / (2 * M) ≤ ((y - R : ℕ) : ℝ) / (M - R : ℕ) := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hp' : 0 < ((M-R : ℕ) : ℝ) := by exact_mod_cast (show 0 < M-R by omega)
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * M) hp',
    Nat.cast_sub (by omega : R ≤ y), Nat.cast_sub (by omega : R ≤ M)]
  have h : 2 * (R : ℝ) ≤ y := by exact_mod_cast hy
  nlinarith [mul_le_mul_of_nonneg_right h hp.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (Nat.cast_nonneg (α := ℝ) R)]

theorem high (hR : 1 ≤ R) (hM : 2 * R ≤ M) (hy : y ≤ M) (h : 2 * R ≤ y) :
    Z M y R ^ 2 ≤ 2 * Z M y (R+1) := by
  have hhalf : (y : ℝ) / M = 2 * ((y : ℝ) / (2 * M)) := by
    rw [mul_comm (2 : ℝ) (M : ℝ), ← div_div, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hle := le_fraction hy hR (by omega : R ≤ M)
  rw [hhalf] at hle
  rw [pow_two, succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hle.trans (mul_le_mul_of_nonneg_left (ratio_ge hR hM h) (by norm_num))) (nonneg M y R)

theorem small (hM : 2 * R ≤ M) (hy : y ≤ M) (h : y < 2 * R) :
    Z M y R ^ 2 ≤ (2 * (R : ℝ) / M) ^ (2 * R) := by
  have hle : (y : ℝ) / M ≤ 2 * (R : ℝ) / M :=
    div_le_div_of_nonneg_right (by exact_mod_cast h.le) (Nat.cast_nonneg _)
  rw [Nat.mul_comm 2 R, pow_mul]
  exact pow_le_pow_left₀ (nonneg M y R)
    ((le_power hy (by omega : R ≤ M)).trans (pow_le_pow_left₀ (by positivity) hle R)) 2

theorem square (hR : 1 ≤ R) (hM : 2 * R ≤ M) (hy : y ≤ M) :
    Z M y R ^ 2 ≤ 2 * Z M y (R+1) + (2 * (R : ℝ) / M) ^ (2 * R) := by
  rcases le_or_gt (2 * R) y with h | h
  · exact (high hR hM hy h).trans (le_add_of_nonneg_right (by positivity))
  · exact (small hM hy h).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (nonneg M y (R+1))))

theorem desc_le_of_order (hk : k ≤ r) (hr : r ≤ y) :
    y.descFactorial k ≤ y.descFactorial r := by
  rw [← Nat.descFactorial_mul_descFactorial hk]
  exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hr k))

/-- Smaller orders have an additive loss only below the higher order. -/
theorem low (y : ℕ) (hk : k ≤ r) :
    y.descFactorial k ≤ y.descFactorial r + r.factorial := by
  rcases le_total r y with hr | hr
  · exact (desc_le_of_order hk hr).trans (Nat.le_add_right _ _)
  · have h := (Nat.descFactorial_le k hr).trans (desc_le_of_order hk le_rfl)
    rw [Nat.descFactorial_self] at h
    exact h.trans (Nat.le_add_left _ _)

theorem low_real (y : ℕ) (hk : k ≤ r) :
    (y.descFactorial k : ℝ) ≤ (y.descFactorial r : ℝ) + r.factorial := by
  exact_mod_cast low y hk

end

end GrossCrossings.Directional.ThreeScoreSquare
