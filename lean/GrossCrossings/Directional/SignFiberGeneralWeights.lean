import GrossCrossings.Directional.SignFiberGeneral
import GrossCrossings.Directional.SignFiberTailInput
import GrossCrossings.Directional.SignFiberAssemblyRate

/-!
# The selected-entry estimate at arbitrary fixed multipliers

The order and sample size can vary simultaneously. The argument applies
to any real sequence W with W/(m log m) → c d and d positive. Only the
last step specializes to powers of two and the critical entropy root.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real Finset SignFiberLocation SignFiberCrossing
  SignFiberTails SignFiberAssemblyRate SignTransition
noncomputable section

variable {p m r : ℕ → ℕ} {c d : ℝ} {W : ℕ → ℝ}

/-- Uniformity of the entropy approximation in the positive parameter
allows substitution of the moving ratio before taking a limit. -/
theorem Scale.moving_product (h : Scale p c) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun n => W n / ((m n : ℝ) * log (m n))) atTop (𝓝 (c*d))) :
    Tendsto (fun n => log (P p (W n) (m n)) / (m n:ℝ)) atTop (𝓝 (f d)) := by
  have hc := h.cpos
  let b (n : ℕ) := W n / ((m n:ℝ) * log (m n)) / c
  have hb : Tendsto b atTop (𝓝 d) := by
    simpa only [b, mul_div_cancel_left₀ _ hc.ne'] using hw.div_const c
  have hf : Continuous f :=
    (continuous_mul_log.comp (continuous_const.add continuous_id')).sub continuous_mul_log
  have hx : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hl : Tendsto (fun n => log (m n:ℝ) / (m n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
  have hu := (h.mean_abs.add (SignFiberComparison.correction_tendsto h.mono)).comp hm
  have he := hu.add (hl.add (hx.const_div_atTop 1))
  simp only [Function.comp_apply, zero_add] at he
  have ht : Tendsto (fun n => log (P p (W n) (m n)) / (m n:ℝ) - f (b n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hm.eventually_gt_atTop 1, hb.eventually (lt_mem_nhds hd)] with n hn hn'
    have hn₁ : 1 < (m n:ℝ) := by exact_mod_cast hn
    have hn₂ := mul_pos (zero_lt_one.trans hn₁) (log_pos hn₁)
    have h₁ := comparison h hn hn'
    have h₂ := SignFiberEntropy.error hn' (zero_lt_one.trans hn)
    rw [show c * b n * ((m n:ℝ) * log (m n)) = W n by
      dsimp only [b]
      rw [mul_div_cancel₀ _ hc.ne', div_mul_cancel₀ _ hn₂.ne']] at h₁
    rw [Real.norm_eq_abs, ← add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have hv := ht.add (hf.continuousAt.tendsto.comp hb)
  rw [zero_add] at hv
  exact hv.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- Equation (4) of the selected-prime note, for each fixed positive v.
The denominators here are the entries pᵢ, not pᵢ + 1. -/
theorem Scale.selected_limit (h : Scale p c) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun n => W n / ((m n : ℝ) * log (m n))) atTop (𝓝 (c*d)))
    (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n =>
      log (∏ i ∈ range (m n), (1 + v * W n / (p i : ℝ))) / (m n : ℝ))
        atTop (𝓝 (f (v*d))) := by
  have hc := h.cpos
  have hw' : Tendsto (fun n => v * W n / ((m n : ℝ) * log (m n))) atTop (𝓝 (c*(v*d))) := by
    simpa only [mul_div_assoc, mul_left_comm v c] using hw.const_mul v
  have ht := (h.moving_product (W := fun n => v * W n) hm (mul_pos hv hd) hw').add
    ((SignFiberComparison.correction_tendsto h.mono).comp hm)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1, hw'.eventually (lt_mem_nhds
    (mul_pos hc (mul_pos hv hd)))] with n hn hh
  have hn' : 1 < (m n:ℝ) := by exact_mod_cast hn
  have hp := (div_pos_iff_of_pos_right
    (mul_pos (zero_lt_one.trans hn') (log_pos hn'))).mp hh
  rw [SignFiberTailInput.log_product h.pos _ hp.le, add_div]
  rfl

theorem Scale.prime_upper (h : Scale p c) (hm : Tendsto m atTop atTop) (hd : 0 < d)
    (hw : Tendsto (fun n => W n / ((m n : ℝ) * log (m n))) atTop (𝓝 (c*d))) :
    PrimeUpper (fun n => range (m n)) (fun i => (p i : ℝ)) W d := by
  refine primeUpper_of_tendsto fun v hv => ?_
  simpa only [card_range] using h.selected_limit hm hd hw v hv

/-- The subexponential score and both exponential endpoint savings follow
for all admissible local probabilities. No rate on the list is needed. -/
theorem Scale.weights (h : Scale p c) (hm : Tendsto m atTop atTop)
    (hw : Tendsto (fun n => (2:ℝ)^(r n-1) / ((m n : ℝ) * log (m n)))
      atTop (𝓝 (c*dStar))) {α : ℕ → ℕ → ℝ}
    (hα : ∀ᶠ n in atTop, ∀ i ∈ range (m n), 0 ≤ α n i ∧ α n i ≤ 1 / ((p i:ℝ) + 1)) :
    ∃ δ γ v, Weights (fun n => range (m n)) α r δ γ v := by
  exact prime_weights dStar_pos f_dStar (by simpa only [card_range] using hm)
    (fun i => Nat.cast_pos.mpr (h.pos i)) hα
    (h.prime_upper (W := fun n => (2:ℝ)^(r n-1)) hm dStar_pos hw)

end
end GrossCrossings.Directional.SignFiberGeneral
