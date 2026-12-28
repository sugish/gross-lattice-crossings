import GrossCrossings.Directional.WindowDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp

/-!
# Normalizing the edge coefficient

The variables are indexed from zero. We separate the density of the
negative logarithm of the squared determinant, the positive basis
multiplicity and the quotient volume. The last two are numerical factors
here. Their interpretation as multiplicity and volume is external.
-/

namespace GrossCrossings.Directional.WindowDensity

open MeasureTheory Filter
open scoped Topology Real

noncomputable section

theorem beta_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 2) / 2) = exponent n + 1 := by
  unfold exponent
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Gamma factors from the product of negative log-beta densities. -/
def gammaDen (n : ℕ) : ℝ :=
  Real.Gamma (exponent n + 1) *
    ∏ j ∈ Finset.range n, Real.Gamma (((j : ℝ) + 1) / 2)

/-- Fundamental volume for the determinant-one slice normalization. -/
def basisDen (n : ℕ) : ℝ :=
  2 ^ (n - 1) * (n.factorial : ℝ) *
    ∏ j ∈ Finset.range (n - 1), (riemannZeta ((j : ℂ) + 2)).re

def edgeConstant (n : ℕ) : ℝ :=
  (2 : ℝ) ^ exponent n * π ^ ((n : ℝ) ^ 2 / 2) / (basisDen n * gammaDen n)

def ballFactor (n : ℕ) : ℝ :=
  π ^ ((n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) / 2)

/-- The convolution expression before cancellation of the gamma factors. -/
def logDensity {n : ℕ} (μ : Measure (Fin n → ℝ)) (t : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * t / 2) * t ^ exponent n *
  Real.Gamma (1 + (n : ℝ) / 2) ^ n / gammaDen n * correction μ (t / 2)

variable {n : ℕ} (μ : Measure (Fin n → ℝ))

theorem cancel_volume (n : ℕ) :
    ballFactor n ^ n * Real.Gamma (1 + (n : ℝ) / 2) ^ n = π ^ ((n : ℝ) ^ 2 / 2) := by
  have hp : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [← mul_pow, ballFactor, div_mul_cancel₀ _ hp.ne',
    ← Real.rpow_mul_natCast Real.pi_pos.le]
  congr 1
  ring

/-- With z = b^n - 1, the volume multiplier b^(n²) is (1 + z)^n. -/
theorem normalize_density {z : ℝ} (hz : 0 ≤ z) :
    ballFactor n ^ n * (1 + z) ^ n * logDensity μ (2 * Real.log (1 + z)) / basisDen n =
      profile μ (edgeConstant n) z := by
  have hs := Real.log_nonneg (show 1 ≤ 1 + z by linarith)
  have he : (1 + z) ^ n * Real.exp (-(n : ℝ) * (2 * Real.log (1 + z)) / 2) = 1 := by
    rw [show -(n : ℝ) * (2 * Real.log (1 + z)) / 2 = -((n : ℝ) * Real.log (1 + z)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (show 0 < 1 + z by linarith),
      mul_inv_cancel₀ (by positivity)]
  rw [logDensity, profile, edgeConstant, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    _ = (ballFactor n ^ n * Real.Gamma (1 + (n : ℝ) / 2) ^ n) *
      ((1 + z) ^ n * Real.exp (-(n : ℝ) * (2 * Real.log (1 + z)) / 2)) *
      ((2 : ℝ) ^ exponent n * Real.log (1 + z) ^ exponent n) *
      correction μ (Real.log (1 + z)) / (basisDen n * gammaDen n) := by ring
    _ = _ := by rw [cancel_volume, he]; ring

private theorem three_gamma : gammaDen 3 = 105 * Real.sqrt π / 16 * (π / 2) := by
  have h3 : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h9 : Real.Gamma (9 / 2) = 105 * Real.sqrt π / 16 := by
    rw [show (9 / 2 : ℝ) = 3 / 2 + 1 + 1 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), h3]
    ring
  have hprod :
      (∏ j ∈ Finset.range 3, Real.Gamma (((j : ℝ) + 1) / 2)) = π / 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    rw [show (((↑(2 : ℕ) : ℝ) + 1) / 2) = 3 / 2 by norm_num,
      show (((↑(1 : ℕ) : ℝ) + 1) / 2) = 1 by norm_num, Nat.cast_zero, zero_add,
      Real.Gamma_one_half_eq, Real.Gamma_one, h3, Finset.prod_range_zero]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [gammaDen, show exponent 3 + 1 = 9 / 2 by norm_num [exponent], h9, hprod]

private theorem three_bases : basisDen 3 = 4 * π ^ 2 * (riemannZeta 3).re := by
  have h2 : (riemannZeta 2).re = π ^ 2 / 6 := by
    have h : riemannZeta 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := by simp [riemannZeta_two]
    exact congrArg Complex.re h
  norm_num [basisDen, Finset.prod_range_succ, Nat.factorial, h2]
  ring

theorem edgeConstant_three :
    edgeConstant 3 = 64 * Real.sqrt 2 * π / (105 * (riemannZeta 3).re) := by
  have h2 : (2 : ℝ) ^ exponent 3 = 8 * Real.sqrt 2 := by
    rw [show exponent 3 = (↑(3 : ℕ) : ℝ) + 1 / 2 by norm_num [exponent],
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.sqrt_eq_rpow]
    ring
  have hπ : π ^ ((↑(3 : ℕ) : ℝ) ^ 2 / 2) = π ^ 4 * Real.sqrt π := by
    rw [show (↑(3 : ℕ) : ℝ) ^ 2 / 2 = (↑(4 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [edgeConstant, three_bases, three_gamma, h2, hπ]
  by_cases h : (riemannZeta 3).re = 0
  · simp [h]
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos_of_pos hp
  field_simp
  ring

theorem density_limit [IsProbabilityMeasure μ] (hw : ∀ᵐ w ∂μ, simplex w) :
    Tendsto (fun z : ℝ => (ballFactor n ^ n * (1 + z) ^ n *
      logDensity μ (2 * Real.log (1 + z)) / basisDen n) / z ^ exponent n)
        (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  apply (profile_limit μ hw (edgeConstant n)).congr'
  filter_upwards [self_mem_nhdsWithin] with z h
  have hp : 0 < z := h
  rw [normalize_density μ hp.le]

end
end GrossCrossings.Directional.WindowDensity
