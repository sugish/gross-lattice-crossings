import GrossCrossings.Directional.SignFiberGeneralAverage

/-!
# From an entry remainder to the constant term of the separation

Only one trial point is used. On a crossing sequence log r is at most
twice log log m eventually. This converts the weighted moving average
to precisely the rate required at the endpoint.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real Finset SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow
noncomputable section

variable {p m n : ℕ → ℕ} {c a : ℝ} {A : ℕ → ℝ}

theorem Scale.log_bound (h : Scale p c) (ha : Power A a) (hm : Cross p A m) :
    ∀ᶠ r : ℕ in atTop, log (r:ℝ) ≤ 2 * G (m r) := by
  let K := c * dStar + 1
  have hc := h.cpos
  have hd := dStar_pos
  have hk : 0 < K := by unfold K; positivity
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht := h.escape hm
  have hh := (h.location ha hm).eventually (gt_mem_nhds (lt_add_one (c*dStar)))
  filter_upwards [hh, (log_r.comp ht).eventually_gt_atTop 1,
    (log_r.comp ht).eventually_gt_atTop (log K + log 2),
    (G_top.comp ht).eventually_gt_atTop (log (4 / log 2)),
    ht.eventually_gt_atTop 0, eventually_gt_atTop 1] with r h₀ h₁ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply] at h₁ h₃ h₄
  have hl := zero_lt_one.trans h₁
  have hx : 0 < (m r:ℝ) := Nat.cast_pos.mpr h₅
  have hu := log_le_log (by positivity) ((div_lt_iff₀ (mul_pos hx hl)).mp h₀).le
  change log ((2:ℝ)^(r-1)) ≤ log (K * ((m r:ℝ) * log (m r))) at hu
  rw [log_pow, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, log_mul hk.ne' (by positivity),
    log_mul hx.ne' hl.ne'] at hu
  have hr : (r:ℝ) ≤ (4 / log 2) * log (m r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
    linarith only [hu, log_le_sub_one_of_pos hl, h₃, hl]
  have hb := log_le_log (Nat.cast_pos.mpr (show 0 < r by omega)) hr
  rw [log_mul (by positivity) hl.ne'] at hb
  unfold G at *
  linarith only [hb, h₄]

theorem Scale.reweight (h : Scale p c) (ha : Power A a) (hm : Cross p A m) {v : ℕ → ℝ}
    (hv : Tendsto (fun i => v i * G i) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ => v (m r) * log r) atTop (𝓝 0) := by
  have ht := (hv.comp (h.escape hm)).abs.mul_const 2
  rw [abs_zero, zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.log_bound ha hm, log_r.eventually_gt_atTop 0,
    (G_top.comp (h.escape hm)).eventually_gt_atTop 0] with r hr hl hg
  rw [Real.norm_eq_abs, Function.comp_apply, abs_mul, abs_mul,
    abs_of_pos hl, abs_of_pos (show 0 < G (m r) from hg)]
  linarith only [mul_le_mul_of_nonneg_left hr (abs_nonneg (v (m r)))]

private theorem denom_bound (h : Scale p c) (i : ℕ) :
    ∑ j ∈ range i, log (1 + 1 / (p j:ℝ)) ≤ log ((i:ℝ) + 1) := by
  have hmin : ∀ j, j + 1 ≤ p j := by
    intro j
    induction j with
    | zero => exact h.pos 0
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.mono (Nat.lt_succ_self _)))
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : (i:ℝ) + 1 ≤ p i := by exact_mod_cast hmin i
    have hb := log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by positivity) hi) 1)
    rw [show (1:ℝ) + 1 / ((i:ℝ) + 1) = ((i:ℝ)+1+1) / ((i:ℝ)+1) by
      rw [add_div, div_self (by positivity)], log_div (by positivity) (by positivity)] at hb
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith

theorem trial_bound (h : Scale p c) {i : ℕ} (hi : 2 ≤ i) :
    |log (score p (trial c i) i) / i| ≤ meanError p c i + 2 * ((log i + 1) / i) := by
  have hi' : 1 < (i:ℝ) := by exact_mod_cast (show 1 < i from hi)
  have hx := zero_lt_one.trans hi'
  have hc := h.cpos
  have hd := dStar_pos
  have hl := log_pos hi'
  have hu : 0 < trial c i := by unfold trial; positivity
  have he : log (P p (trial c i) i) / i = log (score p (trial c i) i) / i + log 2 := by
    have hP : 0 < P p (trial c i) i := by
      unfold P
      exact prod_pos fun _ _ => by positivity
    rw [score_eq, log_div hP.ne' (by positivity), log_pow]
    field_simp
    ring
  have h₁ := comparison h hi hd
  have h₂ := SignFiberEntropy.error hd (show 0 < i by omega)
  rw [f_dStar] at h₂
  have h₃ : (∑ j ∈ range i, log (1 + 1 / (p j:ℝ))) / (i:ℝ) ≤ (log i + 1) / (i:ℝ) := by
    refine div_le_div_of_nonneg_right ((denom_bound h i).trans ?_) hx.le
    have ht := log_le_sub_one_of_pos (show 0 < ((i:ℝ)+1)/i by positivity)
    rw [log_div (by positivity) hx.ne'] at ht
    have hv : ((i:ℝ)+1)/i ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
    linarith
  unfold trial at he ⊢
  unfold meanError
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [h₃,h₄,h₆,he], by linarith only [h₃,h₅,h₇,he]⟩

private theorem tiny :
    Tendsto (fun i : ℕ => ((log i + 1) / (i:ℝ)) * G i) atTop (𝓝 0) := by
  have ht := log_square.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [G_top.eventually_gt_atTop 0, log_r.eventually_gt_atTop 0] with i hi hl
    positivity
  filter_upwards [log_r.eventually_gt_atTop 1] with i hi
  have hl := log_le_sub_one_of_pos (zero_lt_one.trans hi)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, G]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ log (i:ℝ)+1 by linarith)]

theorem Rate.product (h : Rate p c) :
    Tendsto (fun i : ℕ => log (score p (trial c i) i) / i * G i) atTop (𝓝 0) := by
  have ht := h.mean.add (tiny.const_mul 2)
  rw [mul_zero, zero_add] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [G_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with i hi hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hi, ← mul_assoc 2, ← add_mul]
  exact mul_le_mul_of_nonneg_right (trial_bound h.toScale hn) hi.le

theorem Rate.trial_rate (h : Rate p c) (ha : Power A a) (hm : Cross p A m) :
    TrialRate p c m := by
  refine ⟨h.toScale.reweight ha hm h.product, h.toScale.reweight ha hm
    (v := fun i => log ((p (i-1) : ℝ) / (c * i * log i))) ?_⟩
  refine (h.error.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [Function.comp_apply, Nat.sub_add_cancel hi, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]

/-- An entry condition alone suffices for the additive constant. -/
theorem Rate.precision (h : Rate p c) (hm : Cross p full m) (hn : Cross p edge n) :
    Tendsto (fun r : ℕ => μ p full m r - μ p edge n r - reference r / θ)
      atTop (𝓝 0) :=
  h.toScale.constant_term hm hn
    (h.toScale.endpoint_rate full_power hm (h.trial_rate full_power hm))
    (h.toScale.endpoint_rate edge_power hn (h.trial_rate edge_power hn))

end
end GrossCrossings.Directional.SignFiberGeneral
