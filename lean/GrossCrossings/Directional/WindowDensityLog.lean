import GrossCrossings.Directional.WindowDensityTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-! # Changing the first correction from log-volume to excess volume -/

namespace GrossCrossings.Directional.WindowDensity

open Filter
open scoped Topology

noncomputable section

def firstZ (n : ℕ) : ℝ := -(((n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 + 13 * n + 16)) /
  (24 * (n + 3))

theorem firstZ_eq (n : ℕ) : firstCorrection n - exponent n / 2 = firstZ n := by
  unfold firstZ firstCorrection exponent
  field_simp
  ring

theorem log_ratio_slope :
    Tendsto (fun z : ℝ => (Real.log (1 + z) / z - 1) / z) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have ht : Tendsto (fun z : ℝ => (tilt (Real.log (1 + z)) - 1) / Real.log (1 + z))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have upper : Tendsto (fun z : ℝ => 1 / 2 + z) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa only [add_zero] using hz.const_add ((1:ℝ) / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
        with z h hu
      change 0 < z at h
      have hs := Real.log_pos (show 1 < 1 + z by linarith)
      have hb : Real.log (1 + z) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)]
      rw [le_div_iff₀ hs]
      linarith [(tilt_exp hs.le hb).1, Real.add_one_le_exp (Real.log (1 + z) / 2)]
    · filter_upwards [self_mem_nhdsWithin, hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
        with z h hu
      change 0 < z at h
      set s := Real.log (1 + z)
      have hs : 0 < s := Real.log_pos (by linarith)
      have hb : s ≤ z := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)]
      have hp := Real.exp_bound' hs.le (show s ≤ 1 by linarith) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hp
      rw [div_le_iff₀ hs, tilt, if_neg hs.ne', sub_le_iff_le_add, div_le_iff₀ hs]
      linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg s), pow_pos hs 3]
  have he := ht.neg.mul (log_ratio.pow 2)
  simp only [one_pow, mul_one, neg_div] at he ⊢
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with z h
  change 0 < z at h
  have hs := Real.log_pos (show 1 < 1 + z by linarith)
  rw [tilt, if_neg hs.ne', Real.exp_log (show 0 < 1 + z by linarith)]
  field_simp
  ring

theorem log_power_slope (a : ℝ) :
    Tendsto (fun z : ℝ => ((Real.log (1 + z) / z) ^ a - 1) / z)
      (𝓝[>] 0) (𝓝 (-a / 2)) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ a) a 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := a) (Or.inl one_ne_zero))
  have hlt {z : ℝ} (hz : 0 < z) : Real.log (1 + z) / z < 1 := by
    rw [div_lt_iff₀ hz]
    linarith [Real.log_lt_sub_one_of_pos (show 0 < 1 + z by linarith)
      (show 1 + z ≠ 1 by linarith)]
  have hne : Tendsto (fun z : ℝ => Real.log (1 + z) / z) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨log_ratio, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hlt hz).ne
  have ht := ((hasDerivAt_iff_tendsto_slope.mp hd).comp hne).mul log_ratio_slope
  simp only [Function.comp_def, slope_def_field, Real.one_rpow] at ht
  rw [show -a / 2 = a * (-1 / 2) by ring]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn := sub_ne_zero.mpr (hlt hz).ne
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

open MeasureTheory

theorem profile_slope {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (hw : ∀ᵐ w ∂μ, simplex w)
    (hm : ∀ i : Fin n, ∫ w, w i ∂μ = ((i.val : ℝ) + 2) / 2 / (exponent n + 1)) (C : ℝ) :
    Tendsto (fun z : ℝ => (profile μ C z / z ^ exponent n - C) / z)
      (𝓝[>] 0) (𝓝 (C * firstZ n)) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hs : Tendsto (fun z : ℝ => Real.log (1 + z)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hz.const_add 1).log (by norm_num), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z h
    exact Real.log_pos (lt_add_of_pos_right _ h)
  have upper : Tendsto (fun z : ℝ => firstCorrection n + ((n : ℝ) ^ 2 + n / 2) * z)
      (𝓝[>] 0) (𝓝 (firstCorrection n)) := by
    simpa using (hz.const_mul ((n : ℝ) ^ 2 + n / 2)).const_add (firstCorrection n)
  have small (a : ℝ) : ∀ᶠ z in 𝓝[>] (0 : ℝ), a * z < 1 :=
    (hz.const_mul a).eventually (gt_mem_nhds (by simp))
  have hsl : Tendsto (fun z : ℝ => (correction μ z - 1) / z) (𝓝[>] 0)
      (𝓝 (firstCorrection n)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, small 2, small n] with z h u v
      change 0 < z at h
      rw [le_div_iff₀ h]
      linarith [(correction_taylor μ hn hw hm h.le u.le v.le).1]
    · filter_upwards [self_mem_nhdsWithin, small 2, small n] with z h u v
      change 0 < z at h
      rw [div_le_iff₀ h]
      linarith [(correction_taylor μ hn hw hm h.le u.le v.le).2]
  have hb : Tendsto (fun z : ℝ => (Real.log (1 + z) / z) ^ exponent n)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using log_ratio.rpow_const (p := exponent n) (.inl one_ne_zero)
  have ht := (((hb.mul (hsl.comp hs)).mul log_ratio).add
    (log_power_slope (exponent n))).const_mul C
  rw [one_mul, mul_one, neg_div, ← sub_eq_add_neg, firstZ_eq] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z h
  change 0 < z at h
  have p := Real.log_pos (show 1 < 1 + z by linarith)
  simp only [Function.comp_def, profile, Real.div_rpow p.le h.le]
  field_simp
  ring

end

end GrossCrossings.Directional.WindowDensity
