import GrossCrossings.Directional.SignFiberGeneralEndpoint

/-!
# A weighted logarithmic average

To preserve a factor log log m in the comparison error we apply the
unweighted moving-average lemma to x ↦ x |x|. Signed squares cover
the finitely many entries at which either logarithm is negative.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real Finset SignFiberLogAverage
noncomputable section

def G (m : ℕ) := log (log (m:ℝ))

/-- Only a little-oh remainder on the logarithmic scale is required. -/
structure Rate (p : ℕ → ℕ) (c : ℝ) : Prop extends Scale p c where
  error : Tendsto (fun i : ℕ =>
    log ((p i : ℝ) / (c * ((i:ℝ)+1) * log ((i:ℝ)+1))) * G (i+1)) atTop (𝓝 0)

theorem G_top : Tendsto G atTop atTop := tendsto_log_atTop.comp log_r

private def H (x : ℝ) := x * |x|

private theorem compare_square (v : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    |v-w| * w ≤ 2 * |H v - H w| := by
  unfold H
  rw [abs_of_nonneg hw]
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv, show v*v-w*w = (v-w)*(v+w) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hv hw)]
    nlinarith [mul_nonneg (abs_nonneg (v-w)) hv, mul_nonneg (abs_nonneg (v-w)) hw]
  · rw [abs_of_nonpos hv, abs_of_nonpos (sub_nonpos.mpr (hv.trans hw)),
      abs_of_nonpos (show v * -v - w*w ≤ 0 by nlinarith [sq_nonneg v, sq_nonneg w])]
    nlinarith [sq_nonneg (v+w), sq_nonneg v, sq_nonneg w]

private theorem slow_square :
    Tendsto (fun k : ℕ => (k : ℝ) * |H (G (k+1)) - H (G k)|) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun k : ℕ => (k : ℝ) * |G (k+1) - G k|) atTop (𝓝 0) := log_log_slow
  have h₁ : Tendsto (fun k : ℕ => (k : ℝ) * |G (k+1) - G k| * G k) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => G k / log k) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_r
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [G_top.eventually_gt_atTop 0] with k hk
      positivity
    · filter_upwards [G_top.eventually_gt_atTop 0, eventually_gt_atTop 1] with k hk hn
      have hs := log_step (show 1 < (k:ℝ) by exact_mod_cast hn)
      rw [div_eq_inv_mul, G, G, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right hs hk.le
  have h₂ : Tendsto (fun k : ℕ => |G (k+1) - G k|) atTop (𝓝 0) := by
    have ht := h₀.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hk : 0 < (k:ℝ)).ne'
  have hu := (h₀.mul h₂).add (h₁.const_mul 2)
  rw [zero_mul, mul_zero, zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hu
  have hg : Tendsto (fun i : ℕ => G (i+1)) atTop atTop :=
    G_top.comp (tendsto_add_atTop_nat 1)
  filter_upwards [G_top.eventually_gt_atTop 0, hg.eventually_gt_atTop 0] with k hk hk'
  have hp := hk'.le
  rw [H, H, abs_of_nonneg hk.le, abs_of_nonneg hp,
    show G (k+1)*G (k+1) - G k * G k = (G (k+1)-G k) * (G (k+1)+G k) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hp hk.le)]
  nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (G (k+1)-G k))
    (show 0 ≤ (k:ℝ) * |G (k+1)-G k| by positivity)]

variable {p : ℕ → ℕ} {c : ℝ}

private def F (p : ℕ → ℕ) (c : ℝ) (i : ℕ) := log ((p i : ℝ) / (c * ((i:ℝ)+1)))

private theorem Rate.diagonal (h : Rate p c) :
    Tendsto (fun i : ℕ => H (F p c i) - H (G (i+1))) atTop (𝓝 0) := by
  have hc := h.cpos
  have hd : Tendsto (fun i : ℕ => (F p c i - G (i+1)) * G (i+1)) atTop (𝓝 0) := by
    refine h.error.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have hp : 0 < (p i:ℝ) := Nat.cast_pos.mpr (h.pos _)
    have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
    rw [div_mul_eq_div_div, log_div (by positivity) (log_pos (by linarith)).ne',
      F, G, Nat.cast_add, Nat.cast_one]
  have hg : Tendsto (fun i : ℕ => G (i+1)) atTop atTop :=
    G_top.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun i : ℕ => F p c i - G (i+1)) atTop (𝓝 0) := by
    refine (hd.div_atTop hg).congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with i hi
    exact mul_div_cancel_right₀ _ hi.ne'
  have ht := (he.mul he).add (hd.const_mul 2)
  rw [zero_mul, mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 1, he.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<0))]
    with i hi hi'
  rw [H, H, abs_of_nonneg (show 0 ≤ F p c i by linarith),
    abs_of_nonneg (show 0 ≤ G (i+1) by linarith)]
  ring

def meanError (p : ℕ → ℕ) (c : ℝ) (m : ℕ) := (m:ℝ)⁻¹ *
  ∑ i ∈ range m, |log ((p i : ℝ) / (c * ((i:ℝ)+1) * log m))|

private theorem bound_mean (h : Rate p c) {m : ℕ} (hm : 0 < G m) (hn : 1 < m) :
    meanError p c m * G m ≤
      2 * ((m : ℝ)⁻¹ * ∑ i ∈ range m, |H (F p c i) - H (G m)|) := by
  have hc := h.cpos
  have hn' : 1 < (m:ℝ) := by exact_mod_cast hn
  rw [meanError, mul_assoc, mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp : 0 < (p i:ℝ) := Nat.cast_pos.mpr (h.pos _)
  rw [div_mul_eq_div_div, log_div (by positivity) (log_pos hn').ne']
  exact compare_square (F p c i) hm.le

theorem Rate.mean (h : Rate p c) :
    Tendsto (fun m : ℕ => meanError p c m * G m) atTop (𝓝 0) := by
  have ht := (moving_average (f := fun i => H (F p c i)) (g := fun m => H (G m))
    h.diagonal slow_square).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [G_top.eventually_gt_atTop 0] with m hm
    unfold meanError
    positivity
  filter_upwards [G_top.eventually_gt_atTop 0, eventually_gt_atTop 1] with m hm hn
  exact bound_mean h hm hn

end
end GrossCrossings.Directional.SignFiberGeneral
