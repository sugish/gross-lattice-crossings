import GrossCrossings.KernelErrorBudget

/-! The three error comparisons for the radius-20 proof of Theorem 5.3. -/

namespace GrossCrossings.AllPairsReduction

/-- The combined residual error for the two dual lattices at radius 20. -/
noncomputable def errorBound400 (p d e : ℕ) : ℝ :=
  (2 / 5 : ℝ) * Real.sqrt p * (1 / (d : ℝ)^2 + 1 / (e : ℝ)^2)

theorem errorBound400_comm (p d e : ℕ) : errorBound400 p d e = errorBound400 p e d := by
  simp only [errorBound400, add_comm]

private theorem inv_square_le_ninth {d : ℕ} (hd : 3 ≤ d) :
    1 / (d : ℝ)^2 ≤ 1 / 9 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [sq_nonneg ((d : ℝ) - 3)]

theorem error400_small_prime {p d e : ℕ} (hp : p ≤ 100) (hd : 3 ≤ d) (he : 3 ≤ e) :
    errorBound400 p d e < 1 := by
  have hroot : Real.sqrt p ≤ 10 := by
    have h : (p : ℝ) ≤ 100 := by exact_mod_cast hp
    rw [show (100 : ℝ) = (10 : ℝ)^2 by norm_num] at h
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using Real.sqrt_le_sqrt h
  unfold errorBound400
  calc
    _ ≤ (2 / 5 : ℝ) * 10 * (1 / 9 + 1 / 9) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot (by norm_num))
        (add_le_add (inv_square_le_ninth hd) (inv_square_le_ninth he))
        (by positivity) (by norm_num)
    _ < 1 := by norm_num

private theorem sqrt_times_inv_square_le_one {p d : ℕ} (hd : 3 ≤ d) (hp : p ≤ d^4) :
    Real.sqrt p * (1 / (d : ℝ)^2) ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h : (p : ℝ) ≤ ((d : ℝ)^2)^2 := by
    rw [← pow_mul]
    exact_mod_cast hp
  have hroot : Real.sqrt p ≤ (d : ℝ)^2 := by
    simpa only [Real.sqrt_sq (sq_nonneg _)] using Real.sqrt_le_sqrt h
  calc
    _ ≤ (d : ℝ)^2 * (1 / (d : ℝ)^2) := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = 1 := by rw [one_div, mul_inv_cancel₀ (by positivity)]

theorem error400_large_minima {p d e : ℕ} (hd : 3 ≤ d) (he : 3 ≤ e)
    (hd4 : p ≤ d^4) (he4 : p ≤ e^4) : errorBound400 p d e < 1 := by
  have hs := add_le_add (sqrt_times_inv_square_le_one hd hd4) (sqrt_times_inv_square_le_one he he4)
  unfold errorBound400
  calc
    _ = (2 / 5 : ℝ) * (Real.sqrt p * (1 / (d : ℝ)^2) + Real.sqrt p * (1 / (e : ℝ)^2)) := by ring
    _ ≤ (2 / 5 : ℝ) * (1 + 1) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ < 1 := by norm_num

theorem error400_common_minimum {p d : ℕ} (hp : 0 < p) (hd : 3 ≤ d) :
    errorBound400 p d d < (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) / d) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hroot : Real.sqrt (d : ℝ) ≤ d := calc
    _ ≤ Real.sqrt ((d : ℝ)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((d : ℝ) - 1)])
    _ = _ := Real.sqrt_sq hdpos.le
  have hcross : 8 * Real.sqrt (d : ℝ) < 5 * (d : ℝ)^2 := by
    nlinarith [sq_nonneg ((d : ℝ) - 3)]
  have hfrac : (4 / 5 : ℝ) / (d : ℝ)^2 < (1 / 2 : ℝ) / Real.sqrt (d : ℝ) :=
    (div_lt_div_iff₀ (sq_pos_of_pos hdpos) (Real.sqrt_pos.2 hdpos)).2 (by linarith)
  rw [Real.sqrt_div (by positivity)]
  unfold errorBound400
  calc
    _ = Real.sqrt p * ((4 / 5 : ℝ) / (d : ℝ)^2) := by ring
    _ < Real.sqrt p * ((1 / 2 : ℝ) / Real.sqrt (d : ℝ)) :=
      mul_lt_mul_of_pos_left hfrac (by positivity)
    _ = _ := by ring

end GrossCrossings.AllPairsReduction
