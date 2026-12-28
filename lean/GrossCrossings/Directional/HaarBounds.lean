import GrossCrossings.Directional.HaarEdge
import GrossCrossings.Directional.WindowDensityMoment
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Explicit two-sided estimates for the first-window profile

The analytic bounds only need positive log-volume. Their interpretation
as probability bounds applies on the geometric first window.
-/

namespace GrossCrossings.Directional.HaarBounds

open MeasureTheory Filter Asymptotics WindowDensity
open scoped Topology Real

variable {n : ℕ} {b : ℝ}

theorem gammaDen_pos (hn : 1 ≤ n) : 0 < gammaDen n := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold gammaDen
  refine mul_pos (Real.Gamma_pos_of_pos ?_) (Finset.prod_pos fun i _ =>
    Real.Gamma_pos_of_pos (by positivity))
  unfold exponent
  positivity

theorem basisDen_pos (n : ℕ) : 0 < basisDen n := by
  exact mul_pos (show 0 < (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) by positivity)
    (HaarEdge.Z_pos n)

theorem edgeConstant_pos (hn : 1 ≤ n) : 0 < edgeConstant n := by
  unfold edgeConstant
  exact div_pos (by positivity) (mul_pos (basisDen_pos n) (gammaDen_pos hn))

/-- Equation (2), with no need for an upper cutoff on the analytic profile. -/
theorem bounds (hn : 2 ≤ n) (hb : 1 < b ^ n) :
    edgeConstant n * Real.log (b ^ n) ^ exponent n ≤
      profile (weighted (flat n)) (edgeConstant n) (b ^ n - 1) ∧
    profile (weighted (flat n)) (edgeConstant n) (b ^ n - 1) ≤
      edgeConstant n * Real.log (b ^ n) ^ exponent n *
        Real.exp (((n : ℝ) - 1) * Real.log (b ^ n)) := by
  have hn' : 1 ≤ n := by omega
  have := flat_probability hn'
  have h : ∀ᵐ w ∂weighted (flat n), simplex w :=
    (withDensity_absolutelyContinuous (flat n) _).ae_le (flat_simplex n)
  simpa only [add_sub_cancel] using
    profile_bounds (weighted (flat n)) h (sub_nonneg.mpr hb.le) (edgeConstant_pos hn').le

/-- Two explicit bounds for equation (3), valid as soon as n log(b^n) ≤ 1. -/
theorem taylor_bounds (hn : 2 ≤ n) (hb : 1 < b ^ n) (hu : n * Real.log (b ^ n) ≤ 1) :
    edgeConstant n * Real.log (b ^ n) ^ exponent n *
        (1 + Real.log (b ^ n) * firstCorrection n) ≤
      profile (weighted (flat n)) (edgeConstant n) (b ^ n - 1) ∧
    profile (weighted (flat n)) (edgeConstant n) (b ^ n - 1) ≤
      edgeConstant n * Real.log (b ^ n) ^ exponent n *
        (1 + Real.log (b ^ n) * firstCorrection n +
          ((n : ℝ) ^ 2 + n / 2) * Real.log (b ^ n) ^ 2) := by
  have hn' : 1 ≤ n := by omega
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := (Real.log_pos hb).le
  have h := (mul_le_mul_of_nonneg_right h₂ hs).trans hu
  have hp := mul_nonneg (edgeConstant_pos hn').le (Real.rpow_nonneg hs (exponent n))
  obtain ⟨hl, hr⟩ := flat_taylor hn' hs h hu
  rw [profile, add_sub_cancel]
  exact ⟨mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hr hp⟩

/-- The relative remainder in (3) as a right-hand asymptotic in s. -/
theorem taylor_error (hn : 2 ≤ n) :
    (fun s : ℝ => profile (weighted (flat n)) (edgeConstant n) (Real.exp s - 1) /
      (edgeConstant n * s ^ exponent n) - (1 + s * firstCorrection n)) =O[𝓝[>] 0]
        (fun s : ℝ => s ^ 2) := by
  have hn' : 1 ≤ n := by omega
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), (n : ℝ) * s < 1 :=
    (hz.const_mul (n : ℝ)).eventually (gt_mem_nhds (by simp))
  refine IsBigO.of_bound ((n : ℝ) ^ 2 + n / 2) ?_
  filter_upwards [self_mem_nhdsWithin, he] with s hs hu
  change 0 < s at hs
  have h := (mul_le_mul_of_nonneg_right h₂ hs.le).trans hu.le
  have hp := mul_pos (edgeConstant_pos hn') (Real.rpow_pos_of_pos hs (exponent n))
  obtain ⟨hl, hr⟩ := flat_taylor hn' hs.le h hu.le
  rw [profile, add_sub_cancel, Real.log_exp, mul_div_cancel_left₀ _ hp.ne',
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s),
    abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

end GrossCrossings.Directional.HaarBounds
