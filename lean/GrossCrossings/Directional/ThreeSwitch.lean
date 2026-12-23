import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The switch between the two envelopes in dimension three

Section 8 of `paper/directional/pairs/three-threshold.md` uses descending
prime order. Below the switch the envelope is 1+C/(2y), and above it C/y.
Comparing the two on the interval between the switch and one endpoint
suffices. All integrals are with respect to Lebesgue measure.
-/

namespace GrossCrossings.Directional.ThreeSwitch

open MeasureTheory Real

noncomputable section

variable {C w : ℝ}

/-- The logarithmic integral after splitting at the position w. -/
def cost (C w : ℝ) : ℝ :=
  (∫ y in w..(1 : ℝ), log (C / y)) +
  (∫ y in (0 : ℝ)..w, log (1 + C / (2 * y)))

private def high (C y : ℝ) : ℝ := log C - log y

private def low (C y : ℝ) : ℝ := log (y + C / 2) - log y

private theorem log_int : IntervalIntegrable log volume (0 : ℝ) 1 := by
  by_contra hn
  have h := intervalIntegral.integral_undef hn
  rw [integral_log] at h
  norm_num at h

private theorem shift_int (hC : 0 < C) :
    IntervalIntegrable (fun y : ℝ => log (y + C / 2)) volume (0 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  refine (continuousOn_id.add continuousOn_const).log ?_
  intro y hy
  exact (add_pos_of_nonneg_of_pos hy.1 (half_pos hC)).ne'

private theorem high_int (C : ℝ) : IntervalIntegrable (high C) volume 0 1 :=
  intervalIntegrable_const.sub log_int

private theorem low_int (hC : 0 < C) : IntervalIntegrable (low C) volume 0 1 :=
  (shift_int hC).sub log_int

private theorem split (hC : 0 < C) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    cost C w = (∫ y in w..(1 : ℝ), high C y) + (∫ y in (0 : ℝ)..w, low C y) := by
  unfold cost
  congr 1
  · rw [intervalIntegral.integral_of_le hw', intervalIntegral.integral_of_le hw']
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro y hy
    exact Real.log_div hC.ne' (hw.trans_lt hy.1).ne'
  · rw [intervalIntegral.integral_of_le hw, intervalIntegral.integral_of_le hw]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro y hy
    have hp : 0 < y := hy.1
    have e : 1 + C / (2 * y) = (y + C / 2) / y := by
      field_simp
    change log (1 + C / (2 * y)) = low C y
    rw [e]
    exact Real.log_div (add_pos hp (half_pos hC)).ne' hp.ne'

private theorem eval_high (C : ℝ) :
    (∫ y in (0 : ℝ)..1, high C y) = 1 + log C := by
  unfold high
  rw [intervalIntegral.integral_sub intervalIntegrable_const log_int,
    intervalIntegral.integral_const, smul_eq_mul, integral_log, Real.log_one]
  ring

private theorem eval_low (hC : 0 < C) :
    (∫ y in (0 : ℝ)..1, low C y) =
      (1 + C / 2) * log (1 + C / 2) - C / 2 * log (C / 2) := by
  unfold low
  rw [intervalIntegral.integral_sub (shift_int hC) log_int,
    intervalIntegral.integral_comp_add_right log (C / 2),
    integral_log, integral_log, Real.log_one, zero_add]
  ring

/-- Both endpoints have explicit values. -/
theorem endpoints (hC : 0 < C) :
    cost C 0 = 1 + log C ∧
    cost C 1 = (1 + C / 2) * log (1 + C / 2) - C / 2 * log (C / 2) := by
  rw [split hC le_rfl zero_le_one, split hC zero_le_one le_rfl]
  simp [eval_high, eval_low hC]

/-- For any position, comparison on just one of its two sides gives a
dominating endpoint. The singular value at y = 0 is immaterial. -/
theorem cost_le_max_endpoints (hC : 0 < C) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    cost C w ≤ max (cost C 0) (cost C 1) := by
  have hl : Set.uIcc 0 w ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hw, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hw'
  have hr : Set.uIcc w 1 ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hw', Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hw le_rfl
  have h := high_int C
  have l := low_int hC
  rw [split hC hw hw']
  rcases le_total w (C / 2) with hleft | hright
  · apply le_trans _ (le_max_left _ _)
    rw [(endpoints hC).1, ← eval_high, ← intervalIntegral.integral_add_adjacent_intervals
      (h.mono_set hl) (h.mono_set hr), add_comm]
    refine add_le_add (intervalIntegral.integral_mono_on_of_le_Ioo hw
      (l.mono_set hl) (h.mono_set hl) ?_) le_rfl
    intro y hy
    exact sub_le_sub (Real.log_le_log
      (add_pos hy.1 (half_pos hC)) (by linarith [hy.2])) le_rfl
  · apply le_trans _ (le_max_right _ _)
    rw [(endpoints hC).2, ← eval_low hC, ← intervalIntegral.integral_add_adjacent_intervals
      (l.mono_set hl) (l.mono_set hr), add_comm]
    refine add_le_add le_rfl (intervalIntegral.integral_mono_on_of_le_Ioo hw'
      (h.mono_set hr) (l.mono_set hr) ?_)
    intro y hy
    exact sub_le_sub (Real.log_le_log hC (by linarith [hy.1])) le_rfl

/-- The envelope bound of Section 8, with the two integrals evaluated. -/
theorem switch_bound (hC : 0 < C) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (∫ y in w..(1 : ℝ), log (C / y)) +
    (∫ y in (0 : ℝ)..w, log (1 + C / (2 * y))) ≤
    max (1 + log C) ((1 + C / 2) * log (1 + C / 2) - C / 2 * log (C / 2)) := by
  rw [← (endpoints hC).1, ← (endpoints hC).2]
  exact cost_le_max_endpoints hC hw hw'

end

end GrossCrossings.Directional.ThreeSwitch
