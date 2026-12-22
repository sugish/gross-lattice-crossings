import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing the local logarithm by the logarithm of the sample size

The input is the indexed prime number theorem, with indexing starting at
zero. The argument applies to any positive sequence with that asymptotic.
The absolute error is averaged over the entire range, including its first
index. The logarithm of a logarithm is used only at positive arguments
greater than one when taking local differences.
-/

namespace GrossCrossings.Directional.SignFiberLogAverage

open Filter Topology Finset Real

/-- Each consecutive difference occurs at most k times. -/
theorem variation (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, |g (i + 1) - g m| ≤
      ∑ k ∈ range m, (k : ℝ) * |g (k + 1) - g k| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, sub_self, abs_zero, add_zero]
    calc
      _ ≤ ∑ i ∈ range m, (|g (i+1) - g m| + |g m - g (m+1)|) :=
        sum_le_sum fun i _ => abs_sub_le _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, abs_sub_comm (g m)]
        exact add_le_add ih le_rfl

/-- Replace the diagonal comparison g(i+1) by the common value g(m)
when the increments of g are little-oh of the reciprocal index. -/
theorem moving_average {f g : ℕ → ℝ}
    (hf : Tendsto (fun i => f i - g (i + 1)) atTop (𝓝 0))
    (hg : Tendsto (fun k : ℕ => (k : ℝ) * |g (k+1) - g k|) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ i ∈ range m, |f i - g m|) atTop (𝓝 0) := by
  have hlim := hf.abs.cesaro.add hg.cesaro
  rw [abs_zero, zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hlim
  refine Eventually.of_forall fun m => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ i ∈ range m, (|f i - g (i+1)| + |g (i+1) - g m|) :=
      sum_le_sum fun i _ => abs_sub_le _ _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl (variation g m)

/-- Two applications of log y ≤ y − 1 suffice for the adjacent difference. -/
theorem log_step {x : ℝ} (hx : 1 < x) :
    x * |log (log (x+1)) - log (log x)| ≤ (log x)⁻¹ := by
  have hx0 := one_pos.trans hx
  have hl := log_pos hx
  have hmono := log_le_log hx0 (show x ≤ x + 1 by linarith)
  have hl' := hl.trans_le hmono
  have hstep : log (x+1) - log x ≤ x⁻¹ := by
    rw [← log_div (by positivity) hx0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hl hmono)),
    ← log_div hl'.ne' hl.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hx0.le).trans ?_
  calc
    _ = (x / log x) * (log (x+1) - log x) := by field_simp
    _ ≤ (x / log x) * x⁻¹ := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by field_simp

theorem log_log_slow :
    Tendsto (fun k : ℕ => (k : ℝ) * |log (log ((k+1 : ℕ) : ℝ)) - log (log k)|)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hlim.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop 1] with k hk
  rw [Nat.cast_add, Nat.cast_one]
  exact log_step (by exact_mod_cast hk : 1 < (k : ℝ))

/-- Mean absolute logarithmic error for the scale (i+1) log m. -/
theorem mean_abs (p : ℕ → ℕ) (hp : ∀ i, 0 < p i)
    (h : Tendsto (fun i : ℕ => (p i : ℝ) / (((i : ℝ)+1) * log ((i : ℝ)+1))) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
      ∑ i ∈ range m, |log ((p i : ℝ) / (((i : ℝ)+1) * log (m : ℝ)))|) atTop (𝓝 0) := by
  let f (i : ℕ) := log ((p i : ℝ) / ((i : ℝ)+1))
  let g (k : ℕ) := log (log (k : ℝ))
  have hf : Tendsto (fun i => f i - g (i+1)) atTop (𝓝 0) := by
    have hlog := h.log one_ne_zero
    rw [log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have hpi : (0 : ℝ) < p i := by exact_mod_cast hp i
    have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
    dsimp only [f, g]
    rw [div_mul_eq_div_div, log_div (by positivity) (log_pos (by linarith)).ne',
      Nat.cast_add, Nat.cast_one]
  refine (moving_average hf log_log_slow).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  refine congrArg ((m : ℝ)⁻¹ * ·) (sum_congr rfl ?_)
  intro i _
  have hpi : (0 : ℝ) < p i := by exact_mod_cast hp i
  rw [div_mul_eq_div_div, log_div (by positivity) (log_pos hm').ne']

end GrossCrossings.Directional.SignFiberLogAverage
