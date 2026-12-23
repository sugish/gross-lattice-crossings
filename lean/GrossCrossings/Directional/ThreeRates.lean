import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scalar rate comparison in dimension three

The two logarithmic terms have different thresholds. The second cannot
raise the nonnegative envelope above the first. This file also evaluates
the two corresponding integrals with their endpoint singularities.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeRates

open Real Set MeasureTheory intervalIntegral
open scoped Interval

def f (x : ℝ) : ℝ := (1 + x) * log (1 + x) - x * log x

def g (x : ℝ) : ℝ := log x + 1 - log 2

def h (x : ℝ) : ℝ := f x - 2 * log 2

def envelope (x : ℝ) : ℝ := max 0 (max (g x) (h x))

def critical : ℝ := 2 / exp 1

theorem critical_pos : 0 < critical := by unfold critical; positivity

theorem critical_lt_one : critical < 1 := by
  have ht := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  exact (div_lt_one (exp_pos _)).mpr (by linarith)

theorem f_one : f 1 = 2 * log 2 := by
  norm_num [f]

theorem h_one : h 1 = 0 := by rw [h, f_one, sub_self]

theorem g_critical : g critical = 0 := by
  rw [g, critical, log_div (by norm_num) (exp_pos 1).ne', log_exp]
  ring

variable {x : ℝ}

theorem hasDerivAt_f (hx : 0 < x) :
    HasDerivAt f (log (1 + x) - log x) x := by
  have hp : 0 < 1 + x := by linarith
  have hu : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add _
  have hv := hasDerivAt_id' x
  unfold f
  convert (hu.mul (hu.log hp.ne')).sub (hv.mul (hv.log hx.ne')) using 1
  all_goals first | rfl | (field_simp; ring)

theorem strictMonoOn_f : StrictMonoOn f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun y hy => (hasDerivAt_f hy).continuousAt.continuousWithinAt
  · intro y hy
    have hy' : y ∈ Ioi (0 : ℝ) := interior_subset hy
    change 0 < y at hy'
    rw [(hasDerivAt_f hy').deriv]
    exact sub_pos.mpr (log_lt_log hy' (by linarith))

theorem strictMonoOn_g : StrictMonoOn g (Ioi 0) := by
  intro a ha b _ hab
  unfold g
  have hl := log_lt_log (show 0 < a from ha) hab
  linarith

theorem h_pos_iff (hx : 0 < x) : 0 < h x ↔ 1 < x := by
  rw [h, sub_pos, ← f_one]
  exact strictMonoOn_f.lt_iff_lt (show 1 ∈ Ioi (0 : ℝ) from (zero_lt_one : (0 : ℝ) < 1)) hx

theorem g_pos_iff (hx : 0 < x) : 0 < g x ↔ 2 / exp 1 < x := by
  have he := strictMonoOn_g.lt_iff_lt (show critical ∈ Ioi (0 : ℝ) from critical_pos)
    (show x ∈ Ioi (0 : ℝ) from hx)
  rw [g_critical] at he
  exact he

/-- The derivative is positive by the strict logarithmic inequality at `1 + 1 / x`. -/
theorem strictMonoOn_difference : StrictMonoOn (fun y => g y - h y) (Ioi 0) := by
  have aux (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun z => g z - h z) (y⁻¹ - (log (1 + y) - log y)) y :=
    (((Real.hasDerivAt_log hy.ne').add_const 1).sub_const _).sub
      ((hasDerivAt_f hy).sub_const _)
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun y hy => (aux y hy).continuousAt.continuousWithinAt
  · intro y hy
    have hy' : y ∈ Ioi (0 : ℝ) := interior_subset hy
    change 0 < y at hy'
    rw [(aux y hy').deriv, sub_pos, ← log_div (by positivity) hy'.ne']
    have ht : (1 + y) / y = y⁻¹ + 1 := by field_simp
    rw [ht]
    have hh := Real.log_lt_sub_one_of_pos (show 0 < y⁻¹ + 1 by positivity)
      (show y⁻¹ + 1 ≠ 1 by
        have : 0 < y⁻¹ := by positivity
        linarith)
    linarith

theorem h_lt_g_of_one_le (hx : 1 ≤ x) : h x < g x := by
  have hg := (g_pos_iff zero_lt_one).2 critical_lt_one
  have hm := strictMonoOn_difference.monotoneOn
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) from (zero_lt_one : (0 : ℝ) < 1))
    (show x ∈ Ioi (0 : ℝ) from zero_lt_one.trans_le hx) hx
  rw [h_one] at hm
  linarith

theorem envelope_eq (hx : 0 < x) : envelope x = max 0 (g x) := by
  rw [envelope, ← max_assoc]
  apply max_eq_left
  rcases le_total x 1 with h₁ | h₁
  · exact (not_lt.mp (mt (h_pos_iff hx).mp h₁.not_gt)).trans (le_max_left ..)
  · exact (h_lt_g_of_one_le h₁).le.trans (le_max_right ..)

theorem envelope_pos_iff (hx : 0 < x) : 0 < envelope x ↔ 2 / exp 1 < x := by
  rw [envelope_eq hx, lt_max_iff]
  simp [g_pos_iff hx]

theorem envelope_eq_zero_iff (hx : 0 < x) : envelope x = 0 ↔ x ≤ 2 / exp 1 := by
  rw [← not_lt, ← envelope_pos_iff hx, not_lt]
  exact ⟨fun he => he.le, fun hh => le_antisymm hh (le_max_left ..)⟩

theorem envelope_critical : envelope critical = 0 :=
  (envelope_eq_zero_iff critical_pos).mpr le_rfl

theorem h_critical_neg : h critical < 0 := by
  rw [h, sub_neg, ← f_one]
  exact strictMonoOn_f critical_pos (show (1 : ℝ) ∈ Ioi 0 by norm_num) critical_lt_one

/-- The second rate stays a *uniform* positive distance below the envelope.
The gap is smallest at the threshold, where the zero and first rates coincide. -/
theorem envelope_gap (hx : 0 < x) :
    0 < -h critical ∧ -h critical ≤ envelope x - h x := by
  refine ⟨neg_pos.mpr h_critical_neg, ?_⟩
  rcases le_total x critical with h₁ | h₁
  · rw [(envelope_eq_zero_iff hx).mpr h₁, zero_sub, neg_le_neg_iff, h, h]
    exact sub_le_sub (strictMonoOn_f.monotoneOn hx critical_pos h₁) le_rfl
  · have hm := strictMonoOn_difference.monotoneOn (show critical ∈ Ioi (0 : ℝ) from critical_pos)
      (show x ∈ Ioi (0 : ℝ) from hx) h₁
    rw [g_critical, zero_sub] at hm
    rw [envelope_eq hx]
    exact hm.trans (sub_le_sub (le_max_right ..) le_rfl)

theorem envelope_log_ratio (hx : 0 < x) :
    envelope x = max 0 (log (x / critical)) := by
  have he : log (x / critical) = g x := by
    rw [log_div hx.ne' critical_pos.ne', critical, log_div (by norm_num) (exp_pos 1).ne',
      log_exp, g]
    ring
  rw [he, envelope_eq hx]

private theorem ae_log_div (hx : 0 < x) :
    (fun y => log (x / y)) =ᵐ[volume.restrict (Ι (0 : ℝ) 1)] (fun y => log x - log y) := by
  rw [uIoc_of_le zero_le_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ hy => log_div hx.ne' hy.1.ne'

private theorem ae_log_add_div (hx : 0 < x) :
    (fun y => log (1 + x / y)) =ᵐ[volume.restrict (Ι (0 : ℝ) 1)]
      (fun y => log (y + x) - log y) := by
  rw [uIoc_of_le zero_le_one]
  refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
  intro y hy
  have hp : 0 < y := hy.1
  change log (1 + x / y) = log (y + x) - log y
  rw [show 1 + x / y = (y + x) / y by field_simp, log_div (by positivity) hp.ne']

private theorem int_log_shift (x : ℝ) :
    IntervalIntegrable (fun y => log (y + x)) volume (0 : ℝ) 1 := by
  simpa only [add_sub_cancel_right] using
    (intervalIntegrable_log' (a := 0 + x) (b := 1 + x)).comp_add_right x

theorem int_log_div (hx : 0 < x) :
    IntervalIntegrable (fun y => log (x / y)) volume (0 : ℝ) 1 :=
  (intervalIntegrable_const.sub intervalIntegrable_log').congr_ae (ae_log_div hx).symm

theorem int_log_add_div (hx : 0 < x) :
    IntervalIntegrable (fun y => log (1 + x / y)) volume (0 : ℝ) 1 :=
  ((int_log_shift x).sub intervalIntegrable_log').congr_ae (ae_log_add_div hx).symm

theorem integral_log_div (hx : 0 < x) :
    (∫ y in (0 : ℝ)..1, log (x / y)) = log x + 1 := by
  rw [integral_congr_ae_restrict (ae_log_div hx),
    integral_sub intervalIntegrable_const intervalIntegrable_log', intervalIntegral.integral_const,
    integral_log, log_one, smul_eq_mul]
  ring

theorem integral_log_add_div (hx : 0 < x) :
    (∫ y in (0 : ℝ)..1, log (1 + x / y)) = f x := by
  rw [integral_congr_ae_restrict (ae_log_add_div hx),
    integral_sub (int_log_shift x) intervalIntegrable_log', integral_comp_add_right,
    integral_log, integral_log, zero_add, log_one]
  unfold f
  ring

theorem integral_g (hx : 0 < x) :
    (∫ y in (0 : ℝ)..1, log (x / y) - log 2) = g x := by
  rw [integral_sub (int_log_div hx) intervalIntegrable_const, integral_log_div hx,
    intervalIntegral.integral_const, sub_zero, one_smul, g]

theorem integral_h (hx : 0 < x) :
    (∫ y in (0 : ℝ)..1, log (1 + x / y) - 2 * log 2) = h x := by
  rw [integral_sub (int_log_add_div hx) intervalIntegrable_const, integral_log_add_div hx,
    intervalIntegral.integral_const, sub_zero, one_smul, h]

theorem integral_envelope (hx : 0 < x) :
    max 0 (max (∫ y in (0 : ℝ)..1, log (x / y) - log 2)
      (∫ y in (0 : ℝ)..1, log (1 + x / y) - 2 * log 2)) = max 0 (g x) := by
  rw [integral_g hx, integral_h hx]
  exact envelope_eq hx

end GrossCrossings.Directional.ThreeRates
