import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Error comparisons and the minimum-product estimate in the proof of Theorem 5.3. -/

namespace GrossCrossings.AllPairsReduction

/-- The right hand side of the Poisson estimate in Lemma 5.1. -/
noncomputable def errorBound (p d e : ℕ) : ℝ :=
  (1 / 1000 : ℝ) * Real.sqrt p * ((d : ℝ) ^ (-(13 / 4 : ℝ)) + (e : ℝ) ^ (-(13 / 4 : ℝ)))

theorem errorBound_comm (p d e : ℕ) : errorBound p d e = errorBound p e d := by
  simp only [errorBound, add_comm]

private theorem decay_le_one {d : ℕ} (hd : 0 < d) : (d : ℝ) ^ (-(13 / 4 : ℝ)) ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  simpa using Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : -(13 / 4 : ℝ) ≤ 0)

theorem error_small_prime {p d e : ℕ} (hp : p ≤ 100) (hd : 0 < d) (he : 0 < e) :
    errorBound p d e < 1 := by
  have hroot : Real.sqrt p ≤ 10 := by
    have h : (p : ℝ) ≤ 100 := by exact_mod_cast hp
    rw [show (100 : ℝ) = (10 : ℝ)^2 by norm_num] at h
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using Real.sqrt_le_sqrt h
  unfold errorBound
  have hs := add_le_add (decay_le_one hd) (decay_le_one he)
  calc
    _ ≤ (1 / 1000 : ℝ) * Real.sqrt p * (1 + 1) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ < 1 := by linarith

private theorem weighted_decay_le_one {p d : ℕ} (hd : 0 < d) (hpow : p ≤ d ^ 4) :
    Real.sqrt p * (d : ℝ) ^ (-(13 / 4 : ℝ)) ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hroot : Real.sqrt p ≤ (d : ℝ)^2 := by
    have hp' : (p : ℝ) ≤ ((d : ℝ)^2)^2 := by
      rw [← pow_mul]
      exact_mod_cast hpow
    simpa only [Real.sqrt_sq (sq_nonneg _)] using Real.sqrt_le_sqrt hp'
  have hterm := Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : -(13 / 4 : ℝ) ≤ -(2 : ℝ))
  rw [Real.rpow_neg (by positivity) 2, Real.rpow_two] at hterm
  calc
    _ ≤ ((d : ℝ)^2) * ((d : ℝ)^2)⁻¹ :=
      mul_le_mul hroot hterm (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem error_large_minima {p d e : ℕ} (_hp : 0 < p) (hd : 0 < d) (he : 0 < e)
    (hd4 : p ≤ d^4) (he4 : p ≤ e^4) : errorBound p d e < 1 := by
  unfold errorBound
  linarith [weighted_decay_le_one hd hd4, weighted_decay_le_one he he4]

theorem error_common_minimum {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    errorBound p d d < (1/2 : ℝ) * Real.sqrt ((p : ℝ) / d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hterm := Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : -(13 / 4 : ℝ) ≤ -(1/2 : ℝ))
  rw [Real.rpow_neg (by positivity) (1/2), ← Real.sqrt_eq_rpow] at hterm
  have hm := mul_le_mul_of_nonneg_left hterm (Real.sqrt_nonneg (p : ℝ))
  have hpos : 0 < Real.sqrt (p : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by positivity
  rw [Real.sqrt_div (by positivity), div_eq_mul_inv (Real.sqrt (p : ℝ)) (Real.sqrt (d : ℝ))]
  unfold errorBound
  linarith

/-- Cubing bounds the product of unequal minima without fractional exponents. -/
theorem area_small {p d e : ℕ} (hp : 0 < p) (hd : d^4 ≤ p) (he : e^3 ≤ 8*p^2) :
    d*e < 4*p := by
  have hcube : d^3 ≤ p := by
    by_cases h : d = 0
    · simp [h]
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 3 ≤ 4)).trans hd
  have h : (d*e)^3 ≤ (2*p)^3 := calc
    (d*e)^3 = d^3 * e^3 := mul_pow _ _ _
    _ ≤ p*(8*p^2) := Nat.mul_le_mul hcube he
    _ = (2*p)^3 := by ring
  have := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h
  omega

/-- The Hermite bound puts the minimum inside both support cutoffs. -/
theorem min_le_twice {p e : ℕ} (hp : 0 < p) (he : e^3 ≤ 8*p^2) :
    e ≤ 2*p := by
  have h : e^3 ≤ (2*p)^3 := calc
    e^3 ≤ 8*p^2 := he
    _ ≤ 8*p^3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3))
    _ = (2*p)^3 := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h

theorem min_le_cutoff {p e : ℕ} (hp : 0 < p) (he : e^3 ≤ 8*p^2) :
    e ≤ 1369*p :=
  (min_le_twice hp he).trans (by omega)

end GrossCrossings.AllPairsReduction
