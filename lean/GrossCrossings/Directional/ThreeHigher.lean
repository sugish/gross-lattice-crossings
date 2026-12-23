import GrossCrossings.Directional.ThreeGamma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar estimates for the fixed-dimension hyperplane calculation

See sections 4 to 7 of `higher-plane-v15.md`. The dimension cost is
(d-1) log 2. We use the three-dimensional branch comparison before
subtracting the additional cost. The last lemmas concern the algebra
of the finite rank formula, with the geometric coefficients as inputs.
No counting estimate or Haar integration is assumed proved by this file.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeHigher

open Real Set ThreeRates ThreeGamma

/-- Critical ratio for a rank j event with h independent normal directions,
measured on the scale 2^r / (m log m)^h. -/
def rankCritical (j h : ℕ) : ℝ := 2 ^ j / exp (h : ℝ)

theorem rankCritical_pos (j h : ℕ) : 0 < rankCritical j h := by
  unfold rankCritical
  positivity

theorem rank_log_ratio (j h : ℕ) {v : ℝ} (hv : 0 < v) :
    log (v / rankCritical j h) = log v + h - j * log 2 := by
  rw [log_div hv.ne' (rankCritical_pos j h).ne', rankCritical,
    log_div (by positivity) (exp_pos _).ne', log_pow, log_exp]
  ring

theorem rank_positive_iff (j h : ℕ) {v : ℝ} (hv : 0 < v) :
    0 < log v + h - j * log 2 ↔ rankCritical j h < v := by
  rw [← rank_log_ratio j h hv, log_div hv.ne' (rankCritical_pos j h).ne', sub_pos]
  exact Real.log_lt_log_iff (rankCritical_pos j h) hv

/-- Threshold in the convention with 2^(r-1) in the numerator. -/
def threshold (d : ℕ) : ℝ := 2 ^ (d - 2) / exp 1

def cost (d : ℕ) : ℝ := ((d - 1 : ℕ) : ℝ) * log 2

def rate (d : ℕ) (x : ℝ) : ℝ := Γ x - cost d

theorem threshold_pos (d : ℕ) : 0 < threshold d := by
  unfold threshold
  positivity

theorem threshold_three : threshold 3 = critical := by
  norm_num [threshold, critical]

theorem threshold_succ {d : ℕ} (hd : 2 ≤ d) :
    threshold (d+1) = 2 * threshold d := by
  rw [threshold, threshold, show d+1-2 = d-2+1 by omega, pow_succ]
  ring

theorem rankCritical_hyperplane {d : ℕ} (hd : 2 ≤ d) :
    rankCritical (d - 1) 1 = 2 * threshold d := by
  rw [rankCritical, threshold, show d-1 = d-2+1 by omega, pow_succ, Nat.cast_one]
  ring

variable {d : ℕ} {x : ℝ}

theorem critical_le_threshold (hd : 3 ≤ d) : critical ≤ threshold d := by
  rw [← threshold_three, threshold, threshold]
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cost_ge (hd : 3 ≤ d) : 2 * log 2 ≤ cost d := by
  have hn : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d-1 by omega)
  exact mul_le_mul_of_nonneg_right hn (log_pos (by norm_num)).le

theorem hyperplane_log_ratio (hd : 3 ≤ d) (hx : 0 < x) :
    log (x / threshold d) = g x + 2 * log 2 - cost d := by
  have hn : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show d-1 = d-2+1 by omega)
  rw [log_div hx.ne' (threshold_pos d).ne', threshold,
    log_div (by positivity) (exp_pos 1).ne', log_pow, log_exp, g, cost, hn]
  ring

theorem rate_above (hd : 3 ≤ d) (hx : critical ≤ x) :
    rate d x = log (x / threshold d) := by
  rw [hyperplane_log_ratio hd (critical_pos.trans_le hx), rate,
    ← gamma_eq_g_of_critical_le hx]
  ring

theorem rate_threshold (hd : 3 ≤ d) : rate d (threshold d) = 0 := by
  rw [rate_above hd (critical_le_threshold hd), div_self (threshold_pos d).ne', log_one]

theorem gamma_threshold (hd : 3 ≤ d) : Γ (threshold d) = cost d :=
  sub_eq_zero.mp (rate_threshold hd)

theorem rate_neg_iff (hd : 3 ≤ d) (hx : 0 < x) :
    rate d x < 0 ↔ x < threshold d := by
  rw [rate, sub_neg, ← gamma_threshold hd]
  exact strictMonoOn_gamma.lt_iff_lt hx (threshold_pos d)

theorem rate_zero_iff (hd : 3 ≤ d) (hx : 0 < x) :
    rate d x = 0 ↔ x = threshold d := by
  rw [rate, sub_eq_zero, ← gamma_threshold hd]
  exact strictMonoOn_gamma.eq_iff_eq hx (threshold_pos d)

theorem rate_pos_iff (hd : 3 ≤ d) (hx : 0 < x) :
    0 < rate d x ↔ threshold d < x := by
  rw [rate, sub_pos, ← gamma_threshold hd]
  exact strictMonoOn_gamma.lt_iff_lt (threshold_pos d) hx

theorem envelope_formula (hd : 3 ≤ d) (hx : 0 < x) :
    max 0 (rate d x) = max 0 (log (x / threshold d)) := by
  rcases lt_or_ge x (threshold d) with hlt | hge
  · have hl := log_lt_log hx hlt
    rw [log_div hx.ne' (threshold_pos d).ne', max_eq_left ((rate_neg_iff hd hx).mpr hlt).le,
      max_eq_left (sub_nonpos.mpr hl.le)]
  · rw [rate_above hd ((critical_le_threshold hd).trans hge)]

/-- The partial alignment branch has a uniform positive deficit in all d ≥ 3. -/
theorem partial_alignment_gap (hd : 3 ≤ d) (hx : 0 < x) :
    0 < -ThreeRates.h critical ∧
      -ThreeRates.h critical ≤ max 0 (rate d x) - (f x - cost d) := by
  obtain ⟨hp, hgap⟩ := envelope_gap hx
  refine ⟨hp, hgap.trans ?_⟩
  rw [ThreeRates.h, ThreeRates.envelope_eq hx, envelope_formula hd hx,
    hyperplane_log_ratio hd hx]
  rcases le_total (g x) 0 with h₁ | h₁
  · rw [max_eq_left h₁]
    linarith [cost_ge hd, le_max_left (0 : ℝ) (g x + 2 * log 2 - cost d)]
  · rw [max_eq_right h₁]
    linarith [le_max_right (0 : ℝ) (g x + 2 * log 2 - cost d)]

/-- The lower and upper bands overlap strictly at the chosen cutoff. -/
theorem lower_band_margin (hd : 3 ≤ d) :
    2 / 3 < threshold d ∧ Γ (2 / 3) < cost d := by
  have hh : 2 / 3 < threshold d := by
    apply lt_of_lt_of_le _ (critical_le_threshold hd)
    rw [critical, lt_div_iff₀ (exp_pos _)]
    linarith [exp_one_lt_three]
  exact ⟨hh, sub_neg.mp ((rate_neg_iff hd (by norm_num)).mpr hh)⟩

theorem high_cut_margin (hx : 4 / 3 ≤ x) : (5 / 16) * log 2 < log x := by
  have h₁ : (2 : ℝ)^5 < (4 / 3 : ℝ)^16 := by norm_num
  have h₂ := log_lt_log (by positivity) h₁
  rw [log_pow, log_pow] at h₂
  norm_num at h₂
  linarith [log_le_log (show (0 : ℝ) < 4/3 by norm_num) hx]

theorem half_f_lt : f (1 / 2) < 1 := by
  have h₁ : (3 / 2 : ℝ)^3 * 2 < exp 1 ^ 2 := by
    nlinarith [exp_one_gt_d9]
  have h₂ := log_lt_log (by positivity) h₁
  rw [log_mul (by positivity) (by norm_num), log_pow, log_pow, log_exp] at h₂
  norm_num at h₂
  rw [f, show (1 : ℝ) + 1/2 = 3/2 by norm_num, one_div, log_inv]
  linarith

theorem low_cut_margin (hx : 4 / 3 ≤ x) : f (x/2) - 1 - log x < 0 := by
  have hm := strictMonoOn_difference.monotoneOn
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show x / 2 ∈ Ioi 0 by rw [mem_Ioi]; linarith)
    (by linarith)
  have hp : 0 < x := by linarith
  simp only [g, ThreeRates.h, log_div hp.ne' (show (2 : ℝ) ≠ 0 by norm_num),
    one_div, log_inv] at hm
  have hh := half_f_lt
  rw [one_div] at hh
  linarith

/-- Algebraic sign step: the contribution of a deletion may vanish, whereas
the contraction contributes with the strict sign in dimension n. -/
theorem contraction_sign (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ (-1 : ℝ) ^ (n+1) * a) (hb : 0 < (-1 : ℝ) ^ n * b) :
    0 < (-1 : ℝ) ^ (n+1) * (a-b) := by
  rw [mul_sub]
  have h : (-1 : ℝ) ^ (n+1) * b = -((-1 : ℝ) ^ n * b) := by rw [pow_succ]; ring
  rw [h]
  linarith

/-- Rank polynomial from equation (13), with the coefficients supplied. -/
def rankPolynomial (d j : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ l ∈ Finset.Ico j d, a l * t ^ (d*l)

theorem rank_remainder {j : ℕ} (hj : j < d) (a : ℕ → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |rankPolynomial d j a t - a j * t ^ (d*j)| ≤
       (∑ l ∈ Finset.Ico (j+1) d, |a l|) * t ^ (d*(j+1)) := by
  have hI : Finset.Ico j d = insert j (Finset.Ico (j+1) d) := by
    ext l
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [rankPolynomial, hI, Finset.sum_insert (by simp), add_sub_cancel_left,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.1 ht.2 (Nat.mul_le_mul_left d (Finset.mem_Ico.mp hi).1))
    (abs_nonneg _)

end GrossCrossings.Directional.ThreeHigher
