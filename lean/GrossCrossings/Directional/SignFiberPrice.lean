import GrossCrossings.Directional.SignFiberPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paying the moving-level error at growing order

This is the scalar step after a smooth equidistribution estimate. It
does not assume Stirling's formula, the prime number theorem or an
asymptotic expansion of the center.
-/

namespace GrossCrossings.Directional.SignFiberPrice

open Filter Topology Real

/-- The factorial lower bound with its linear loss. -/
theorem log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul (by positivity) (by positivity)]
    by_cases h : m = 0
    · subst m
      norm_num
    have hm : (0 : ℝ) < m := by positivity
    have h₁ := log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    rw [log_div (by positivity) hm.ne'] at h₁
    have h₂ := (le_div_iff₀ hm).mp (show log ((m : ℝ) + 1) - log m + 1 ≤
      ((m : ℝ) + 1) / m by linarith)
    nlinarith

/-- A fixed multiple of m log m suffices in place of a critical limit. -/
theorem rank_cost {m r : ℕ} {C t : ℝ} (hm : 1 < (m : ℝ)) (hr : 1 ≤ r)
    (hC : 0 < C) (ht : 0 < t)
    (hw : (2 : ℝ) ^ (r - 1) ≤ C * m * log m) :
    (r : ℝ) * log 2 ≤ (1 + t) * log m + log (2 * C) - log t - 1 := by
  have hm' := zero_lt_one.trans hm
  have hl := log_pos hm
  have h := log_le_log (by positivity : 0 < (2 : ℝ)^r)
    (show (2 : ℝ)^r ≤ (2 * C) * m * log m by
      calc
        _ = 2 * (2 : ℝ)^(r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        _ ≤ _ := by linarith)
  rw [log_pow, log_mul (by positivity) hl.ne', log_mul (by positivity) hm'.ne'] at h
  have h' := log_le_sub_one_of_pos (mul_pos ht hl)
  rw [log_mul ht.ne' hl.ne'] at h'
  nlinarith


/-- Level cost in log coordinates. The last fixed power j pays for both
the derivatives and the number of square classes. -/
theorem log_charge {m r : ℕ} {p k A η δ C t j b : ℝ}
    (hm : 1 < (m : ℝ)) (hr : 1 ≤ r)
    (hC : 0 < C) (ht : 0 < t) (hj : 0 ≤ j) (hη : 0 < η)
    (hw : (2 : ℝ) ^ (r - 1) ≤ C * m * log m)
    (hk : (m.factorial : ℝ) ≤ k) (hp : log k ≤ η * log p)
    (hδ : (A + 1 + 2 * t) * η ≤ δ)
    (hL : 0 ≤ A) (hlog : 1 ≤ log m)
    (hlarge : 1 + 2 * t + log (2 * C) - log t - 1 + j * log 2 + b ≤ t * log m) :
    -δ * log p + A * log k + ((r : ℝ) + j) * log ((2 : ℝ) ^ (m - 1)) ≤ -b * m := by
  have hm' : 0 ≤ (m : ℝ) := by positivity
  have h₁ := (log_factorial m).trans (log_le_log (by positivity) hk)
  have h₂ := rank_cost hm hr hC ht hw
  have hk' : 0 ≤ log k := by nlinarith
  have hp' : 0 ≤ log p := nonneg_of_mul_nonneg_right (hk'.trans hp) hη
  have h₃ : (A + 1 + 2 * t) * log k ≤ δ * log p :=
    (mul_le_mul_of_nonneg_left hp (show 0 ≤ A + 1 + 2 * t by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδ hp')
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + 2 * t by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₂ hm'
  have h₆ := mul_le_mul_of_nonneg_right hlarge hm'
  have h₇ : log ((2 : ℝ) ^ (m - 1)) ≤ m * log 2 := by
    rw [log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1)
      (log_nonneg (by norm_num))
  linarith [mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (r : ℝ) + j by positivity)]

/-- Arbitrary prescribed exponential saving in the number of inputs.
The lower bound on k is independent of the distribution of its factors. -/
theorem charge {m r : ℕ → ℕ} {p k : ℕ → ℝ} {A η δ C : ℝ}
    (hm : Tendsto m atTop atTop) (hr : ∀ᶠ i in atTop, 1 ≤ r i)
    (hC : 0 < C) (hη : 0 < η) (hA : 0 ≤ A) (hδ : (A + 1) * η < δ)
    (hw : ∀ᶠ i in atTop, (2 : ℝ) ^ (r i - 1) ≤ C * m i * log (m i))
    (hk : ∀ᶠ i in atTop, ((m i).factorial : ℝ) ≤ k i)
    (hp : ∀ᶠ i in atTop, 0 < p i ∧ k i ≤ (p i) ^ η)
    (j : ℕ) (b : ℝ) :
    ∀ᶠ i in atTop, (p i) ^ (-δ) * (k i) ^ A * ((2 : ℝ) ^ (m i - 1)) ^ (r i + j) ≤
      exp (-b * m i) := by
  let t := (δ / η - (A + 1)) / 2
  have hd : A + 1 < δ / η := (lt_div_iff₀ hη).mpr hδ
  have ht : 0 < t := by unfold t; linarith
  have hδ' : (A + 1 + 2 * t) * η ≤ δ := by
    rw [← le_div_iff₀ hη]
    unfold t
    linarith
  have hcast : Tendsto (fun i => (m i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hl : Tendsto (fun i => log (m i)) atTop atTop := tendsto_log_atTop.comp hcast
  filter_upwards [hr, hw, hk, hp, hcast.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop 1), hl.eventually (eventually_ge_atTop
      ((1 + 2 * t + log (2 * C) - log t - 1 + j * log 2 + b) / t))]
    with i hr' hw' hk' hp' hm' hl' hlarge
  have hk0 : 0 < k i := lt_of_lt_of_le (by positivity) hk'
  have hklog := log_le_log hk0 hp'.2
  rw [log_rpow hp'.1] at hklog
  have hp0 := hp'.1
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hp0, log_rpow hk0,
    log_pow, Nat.cast_add]
  exact log_charge hm' hr' hC ht (Nat.cast_nonneg j) hη hw' hk' hklog hδ' hA hl'
    ((div_le_iff₀' ht).mp hlarge)

end GrossCrossings.Directional.SignFiberPrice
