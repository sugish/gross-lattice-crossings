import GrossCrossings.Directional.ArrivalPopulation

/-!
# The logarithmic size of a dyadic prime interval

Apply the real inequality from Mathlib's Bertrand proof at one
sixteenth of the argument. This leaves a positive multiple of n
after accounting for the primorial and all small prime powers.
-/

namespace GrossCrossings.Directional.Arrival
open Real

private theorem small_contribution {y : ℝ} (hy : 512 ≤ y) :
    log y + √(2*y) * log (2*y) ≤ y * log 4 / 3 := by
  have hpos : 0 < y := by linarith
  have h := Real.log_le_log (by positivity) (Bertrand.real_main_inequality hy)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hpos.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h
  linarith only [h]

private theorem log_scale {y : ℝ} (hy : 16 ≤ y) :
    log (16*y) ≤ 2 * log y := by
  have hpos : 0 < y := by linarith
  rw [Real.log_mul (by norm_num) hpos.ne']
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 16) hy]

theorem small_scaled {x : ℝ} (hx : 8192 ≤ x) :
    log x + √(2*x) * log (2*x) ≤ x * log 4 / 6 := by
  let y := x / 16
  have hy : 512 ≤ y := by unfold y; linarith
  have h := small_contribution hy
  have hl : log x ≤ 2 * log y := by
    convert log_scale (show 16 ≤ y by linarith) using 2
    unfold y
    ring
  have hl' : log (2*x) ≤ 2 * log (2*y) := by
    convert log_scale (show 16 ≤ 2*y by linarith) using 2
    unfold y
    ring
  have hr : √(2*x) = 4 * √(2*y) := by
    rw [show 2*x = 16 * (2*y) by unfold y; ring,Real.sqrt_mul (by norm_num)]
    rw [show √(16:ℝ) = 4 by exact (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
  rw [hr]
  have hln := Real.log_nonneg (show 1 ≤ y by linarith)
  have he : x = 16*y := by unfold y; ring
  have he' : x * log 4 = 16*y * log 4 := by rw [he]
  linarith only [h,hl,hln,mul_le_mul_of_nonneg_left hl' (Real.sqrt_nonneg (2*y)),he']

private theorem central_log {n : ℕ} (hn : 8192 ≤ n) :
    (n:ℝ) * log 4 ≤ log n + √(2*n) * log (2*n) + (2*n/3) * log 4 +
      (population n).card * log (2*n) := by
  have hnat := (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans
    (Nat.mul_le_mul_left n (central_bound (by omega)))
  have hreal : (4:ℝ)^n ≤ (n:ℝ) * ((2*n)^Nat.sqrt (2*n) *
      4^(2*n/3 : ℕ) * (2*n)^(population n).card) := by exact_mod_cast hnat
  have h8192 : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have h := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul hpos.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow] at h
  have hrt : (Nat.sqrt (2*n) : ℝ) ≤ √(2*n) := by
    simpa using Real.nat_sqrt_le_real_sqrt (a := 2*n)
  have hdiv : ((2*n/3 : ℕ) : ℝ) ≤ 2*n/3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast Nat.div_mul_le_self (2*n) 3
  linarith only [h, mul_le_mul_of_nonneg_right hrt
    (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*n)),
    mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

theorem population_lower {n : ℕ} (hn : 8192 ≤ n) :
    log 4 / 12 * (n:ℝ) ≤ (population n).card * log (n:ℝ) := by
  have h : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have ht : log (2*n) ≤ 2 * log (n:ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith : (2:ℝ) ≤ n)]
  linarith only [central_log hn, small_scaled h,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (population n).card)]

end GrossCrossings.Directional.Arrival
