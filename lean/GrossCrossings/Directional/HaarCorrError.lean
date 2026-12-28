import GrossCrossings.Directional.WindowDensityMoment
import Mathlib.Analysis.Asymptotics.Defs

/-! # Quadratic error for the simplex correction in the excess-volume variable -/

namespace GrossCrossings.Directional.HaarCorrError

open Filter Asymptotics WindowDensity
open scoped Topology

/-- A two-sided bound on a concrete interval, with no derivative hypothesis. -/
theorem correction_bounds {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : 0 ≤ z) (hz₂ : 2 * z ≤ 1) (hzn : n * z ≤ 1) :
    -(firstCorrection n / 2) * z ^ 2 ≤
      correction (weighted (flat n)) (Real.log (1 + z)) - (1 + z * firstCorrection n) ∧
    correction (weighted (flat n)) (Real.log (1 + z)) - (1 + z * firstCorrection n) ≤
      ((n : ℝ) ^ 2 + n / 2) * z ^ 2 := by
  have hs := Real.log_nonneg (show 1 ≤ 1 + z by linarith)
  have hu : Real.log (1 + z) ≤ z := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)]
  have hl : z - z ^ 2 / 2 ≤ Real.log (1 + z) := by
    have h := (div_le_iff₀ (show 0 < z + 2 by linarith)).mp
      (Real.le_log_one_add_of_nonneg hz)
    linarith [mul_le_mul_of_nonneg_right hu hz]
  have ha : 0 ≤ firstCorrection n := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold firstCorrection
    positivity
  obtain ⟨h₁, h₂⟩ := flat_taylor hn hs (by linarith)
    ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)).trans hzn)
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl ha]
  · have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hu 2)
      (show 0 ≤ (n : ℝ) ^ 2 + n / 2 by positivity)
    linarith [mul_le_mul_of_nonneg_right hu ha]

theorem correction_error {n : ℕ} (hn : 1 ≤ n) :
    (fun z : ℝ => correction (weighted (flat n)) (Real.log (1 + z)) -
      (1 + z * firstCorrection n)) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  have h : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hsmall (a : ℝ) : ∀ᶠ z in 𝓝[>] (0 : ℝ), a * z < 1 :=
    (h.const_mul a).eventually (gt_mem_nhds (by simp))
  refine IsBigO.of_bound (max (firstCorrection n / 2) ((n : ℝ) ^ 2 + n / 2)) ?_
  filter_upwards [self_mem_nhdsWithin, hsmall 2, hsmall n] with z hz hu hv
  change 0 < z at hz
  obtain ⟨hl, hh⟩ := correction_bounds hn hz.le hu.le hv.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z), abs_le]
  refine ⟨?_, hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  rw [neg_mul] at hl
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) hl

end GrossCrossings.Directional.HaarCorrError
