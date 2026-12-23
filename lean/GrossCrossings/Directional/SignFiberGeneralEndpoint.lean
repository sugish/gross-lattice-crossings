import GrossCrossings.Directional.SignFiberGeneralPrecision

/-!
# A single trial score controls the endpoint

The change in a log factor when the numerator varies is smallest at the
largest entry. Thus an estimate at one fixed entropy ratio replaces a
uniform expansion and quantitative inversion of the entropy function.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Finset Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow
noncomputable section

variable {p m : ℕ → ℕ} {c a u w : ℝ} {A : ℕ → ℝ} {i : ℕ}

private theorem positive_factor (p : ℕ → ℕ) (hw : 0 < w) (i : ℕ) :
    0 < factor p w i := by unfold factor; positivity

private theorem oriented (hp : StrictMono p) (hi : 0 < i) (hu : 0 < u) (huw : u ≤ w) :
    0 ≤ log (factor p w (i-1)) - log (factor p u (i-1)) ∧
    log (factor p w (i-1)) - log (factor p u (i-1)) ≤
      log (score p w i) / i - log (score p u i) / i := by
  have hw := hu.trans_le huw
  have he (j : ℕ) : log (factor p w j) - log (factor p u j) =
      log (((p j : ℝ) + w) / ((p j : ℝ) + u)) := by
    rw [← log_div (positive_factor p hw _).ne' (positive_factor p hu _).ne', factor, factor,
      div_div_div_cancel_right₀ (by positivity)]
  constructor
  · rw [he]
    exact log_nonneg ((one_le_div (by positivity)).mpr (add_le_add_right huw _))
  · have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
    rw [← sub_div, le_div_iff₀ hi', score, score,
      log_prod (fun j _ => (positive_factor p hw j).ne'),
      log_prod (fun j _ => (positive_factor p hu j).ne'), ← sum_sub_distrib]
    refine le_trans (b := ∑ _j ∈ range i,
      (log (factor p w (i-1)) - log (factor p u (i-1)))) ?_ (sum_le_sum fun j hj => ?_)
    · rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    rw [he, he]
    refine log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have hj' : (p j : ℝ) ≤ p (i-1) :=
      Nat.cast_le.mpr (hp.monotone (Nat.le_sub_one_of_lt (mem_range.mp hj)))
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr huw)]

theorem last_factor_bound (hp : StrictMono p) (hi : 0 < i) (hu : 0 < u) (hw : 0 < w) :
    |log (factor p w (i-1)) - log (factor p u (i-1))| ≤
      |log (score p w i) / i - log (score p u i) / i| := by
  rcases le_total u w with h|h
  · obtain ⟨h₀,h₁⟩ := oriented hp hi hu h
    exact (abs_of_nonneg h₀).le.trans (h₁.trans (le_abs_self _))
  · obtain ⟨h₀,h₁⟩ := oriented hp hi hw h
    rw [abs_sub_comm, abs_sub_comm (log (score p w i) / i)]
    exact (abs_of_nonneg h₀).le.trans (h₁.trans (le_abs_self _))

def trial (c : ℝ) (i : ℕ) := c * dStar * ((i:ℝ) * log i)

theorem trial_factor_bound (hp : ∀ j, 0 < p j) (hi : 1 < i) (hc : 0 < c) :
    |log (factor p (trial c i) (i-1)) + θ| ≤
      |log ((p (i-1) : ℝ) / ((c * i) * log i))| + log (1 + 1 / (p (i-1):ℝ)) := by
  have hi' : 1 < (i : ℝ) := by exact_mod_cast hi
  have hl := log_pos hi'
  have hd := dStar_pos
  have hx : 0 < (p (i-1) : ℝ) := Nat.cast_pos.mpr (hp _)
  have hu : 0 < trial c i := by unfold trial; positivity
  have h := SignFiberComparison.local_bound hx
    (show 0 < (c * i) * log i by positivity) hu
  rw [show trial c i / (c * i * log i) = dStar by unfold trial; field_simp] at h
  rw [factor, mul_comm 2, div_mul_eq_div_div, log_div (by positivity) (by norm_num), θ,
    sub_add_sub_cancel]
  exact h

/-- All arithmetic information required at the trial point. -/
structure TrialRate (p : ℕ → ℕ) (c : ℝ) (m : ℕ → ℕ) : Prop where
  product : Tendsto (fun r : ℕ => log (score p (trial c (m r)) (m r)) / m r * log r)
    atTop (𝓝 0)
  endpoint : Tendsto (fun r : ℕ =>
    log ((p (m r-1) : ℝ) / (c * m r * log (m r))) * log r) atTop (𝓝 0)

theorem log_square : Tendsto (fun r : ℕ => log (r:ℝ)^2 / r) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem Scale.cross_rate (h : Scale p c) (ha : Power A a) (hm : Cross p A m) :
    Tendsto (fun r : ℕ => log (score p (2^(r-1)) (m r)) / m r * log r) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℕ => log (r:ℝ)^2 / m r) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ log_square
    filter_upwards [h.beyond hm, eventually_gt_atTop 0] with r hr hp
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hr)
  have hu := (ha.at_cross hm).mul ht
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [log_r.eventually_gt_atTop 0] with r hr
  rw [sq, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hr.ne', div_mul_eq_mul_div]

theorem Scale.last_correction (h : Scale p c) (hm : Cross p A m) :
    Tendsto (fun r : ℕ => log (1 + 1 / (p (m r-1) : ℝ)) * log r) atTop (𝓝 0) := by
  have hlo : Tendsto (fun r : ℕ => log (r:ℝ) / r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hlo
  · filter_upwards [log_r.eventually_gt_atTop 0] with r hr
    exact mul_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) hr.le
  · filter_upwards [h.beyond hm, log_r.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with r hr hl hr'
    have hb : ∀ j, j + 1 ≤ p j := by
      intro j
      induction j with
      | zero => exact h.pos 0
      | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.mono (Nat.lt_succ_self _)))
    have hp : (r : ℝ) ≤ p (m r-1) := Nat.cast_le.mpr (by have := hb (m r-1); omega)
    rw [show log (r:ℝ) / r = (1 / (r:ℝ)) * log r by ring]
    have hv := log_le_sub_one_of_pos (show 0 < 1 + 1 / (p (m r-1) : ℝ) by positivity)
    have ht := div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hr') hp
    linarith only [mul_le_mul_of_nonneg_right (show log (1 + 1 / (p (m r-1) : ℝ)) ≤
      1 / (r : ℝ) by linarith) hl.le]

theorem Scale.endpoint_rate (h : Scale p c) (ha : Power A a) (hm : Cross p A m)
    (ht : TrialRate p c m) : EndpointRate p m := by
  have hz := ((h.cross_rate ha hm).sub ht.product).abs.add
    (ht.endpoint.abs.add (h.last_correction hm))
  rw [sub_zero, abs_zero, add_zero, zero_add] at hz
  unfold EndpointRate
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [(h.escape hm).eventually_gt_atTop 1, log_r.eventually_gt_atTop 0] with r hr hl
  have hd := dStar_pos
  have hc := h.cpos
  have hr' : 1 < (m r : ℝ) := by exact_mod_cast hr
  have hm' := log_pos hr'
  have hu : 0 < trial c (m r) := by unfold trial; positivity
  have hv := last_factor_bound h.mono (zero_lt_one.trans hr) hu
    (by positivity : 0 < (2:ℝ)^(r-1))
  have hf := trial_factor_bound h.pos hr h.cpos
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hl, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hl.le
  rw [κ, ← abs_neg, neg_sub, sub_neg_eq_add]
  refine le_trans ?_ (add_le_add hv hf)
  refine Eq.trans_le ?_ (abs_add_le _ _)
  congr 1
  ring

end
end GrossCrossings.Directional.SignFiberGeneral
