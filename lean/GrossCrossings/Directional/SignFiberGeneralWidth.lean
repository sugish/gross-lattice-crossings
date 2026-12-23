import GrossCrossings.Directional.SignFiberGeneralPower

/-!
# Logarithmic separation from exact endpoints

No rate for the asymptotic of the entries is needed. Decreasing factors
bound the secant slope between the two endpoint slopes. This gives an
asymptotic equivalent for the width, not an additive o(1) approximation.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow
noncomputable section

variable {p m n : ℕ → ℕ} {c a b : ℝ} {A B : ℕ → ℝ}

theorem Scale.shifted (h : Scale p c) (hm : Tendsto m atTop atTop) (j : ℤ) :
    Tendsto (fun r => (p (shift (m r) j) : ℝ) / ((m r : ℝ) * log (m r))) atTop (𝓝 c) := by
  have hx : Tendsto (fun r => (m r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hy : Tendsto (fun r => shift (m r) j) atTop atTop := SignFiberShift.index_atTop hm j
  have ht := (h.asymp.comp hy).mul (SignFiberShift.translate_scale hx ((j : ℝ) + 1))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually_ge_atTop j.natAbs, hy.eventually_gt_atTop 0] with r he hi
  have hn : 0 < (shift (m r) j : ℝ) := Nat.cast_pos.mpr hi
  have h₁ : 1 < (shift (m r) j : ℝ) + 1 := lt_add_of_pos_left _ hn
  have h₂ := mul_pos (zero_lt_one.trans h₁) (log_pos h₁)
  dsimp only [Function.comp_apply]
  rw [← add_assoc (m r : ℝ) (j : ℝ) 1, ← shift_cast _ _ (by omega),
    ← mul_div_assoc, div_mul_cancel₀ _ h₂.ne']

/-- The endpoint constant c cancels from each local slope. -/
theorem Scale.factor_limit (h : Scale p c) (ha : Power A a) (hm : Cross p A m) (j : ℤ) :
    Tendsto (fun r : ℕ => log (factor p (2^(r-1)) (shift (m r) j))) atTop (𝓝 (-θ)) := by
  have hmt := h.escape hm
  have hp : Tendsto (fun r => (p (shift (m r) j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (h.mono.tendsto_atTop.comp (SignFiberShift.index_atTop hmt j))
  have hw : Tendsto (fun r : ℕ => (2 : ℝ)^(r-1) / (p (shift (m r) j) : ℝ))
      atTop (𝓝 dStar) := by
    have ht := (h.location ha hm).div (h.shifted hmt j) h.cpos.ne'
    rw [mul_div_cancel_left₀ _ h.cpos.ne'] at ht
    refine ht.congr' ?_
    filter_upwards [hmt.eventually_gt_atTop 1] with r hr
    have hr' : 1 < (m r:ℝ) := by exact_mod_cast hr
    exact div_div_div_cancel_right₀ (mul_pos (zero_lt_one.trans hr') (log_pos hr')).ne' _ _
  refine (slope (r := id) tendsto_id hmt dStar_pos.le j hp hw).congr' ?_
  filter_upwards [eventually_ge_atTop 4, hmt.eventually_ge_atTop j.natAbs] with r hr hs
  exact step_D p hr _ _ (by omega)

theorem Scale.steps (h : Scale p c) (ha : Power A a) (hm : Cross p A m) (j : ℤ) :
    Tendsto (fun r : ℕ => step (U p A r) (m r) j) atTop (𝓝 (-θ)) := by
  refine (h.factor_limit ha hm j).congr' ?_
  filter_upwards [ha.pos, (h.escape hm).eventually_ge_atTop j.natAbs, eventually_ge_atTop 2]
    with r hr hs ht
  have hw : 1 < (2 : ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  have hshift : shift (m r) (j+1) = shift (m r) j + 1 := by unfold shift; omega
  rw [step, hshift, U, U, score_succ, ← mul_assoc,
    log_mul (mul_pos hr (score_pos p hw _)).ne' (factor_pos p hw _).ne', add_sub_cancel_left]

theorem Scale.rounded (h : Scale p c) (ha : Power A a) (hm : Cross p A m)
    {R : ℕ → ℕ} (hr : Tendsto R atTop atTop) {t : ℝ}
    (ht : Tendsto (fun i => (m (R i) : ℝ) - μ p A m (R i)) atTop (𝓝 t)) (j : ℤ) :
    0 ≤ t ∧ t ≤ 1 ∧
    Tendsto (fun i => U p A (R i) (shift (m (R i)) j)) atTop (𝓝 (excess j t)) := by
  have hh : ∀ᶠ i in atTop, IsCrossing (U p A (R i)) (m (R i)) := hr.eventually hm
  obtain ⟨ht₁, ht₂⟩ := phase_limit_mem hh ht
  refine ⟨ht₁, ht₂, model_limit hh (fun k => (h.steps ha hm k).comp hr) ht j ?_⟩
  filter_upwards [hr.eventually ha.pos, hr.eventually_ge_atTop 2] with i hi hi'
  exact mul_pos hi (score_pos p (one_lt_pow₀ (by norm_num) (by omega)) _)

theorem Power.ordered (ha : Power A a) (hb : Power B b) (hab : b < a)
    (hm : Cross p A m) (hn : Cross p B n) : ∀ᶠ r in atTop, n r ≤ m r := by
  filter_upwards [ha.pos, hb.pos, hb.rate.eventually_lt ha.rate hab, log_r.eventually_gt_atTop 0,
    hm, hn, eventually_ge_atTop 2] with r hra hrb hlt hl h₁ h₂ hr
  have hAB := (log_lt_log_iff hrb hra).mp ((div_lt_div_iff_of_pos_right hl).mp hlt)
  by_contra! hmn
  have hi := h₂.before (m r) (by have := h₁.two_le; omega) hmn
  have hw : 1 < (2 : ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  exact hi.not_ge ((mul_le_mul_of_nonneg_right hAB.le (score_pos p hw (m r)).le).trans h₁.upper)

private theorem bounds {r i k : ℕ} (hp : StrictMono p) (hr : 2 ≤ r) (hik : i ≤ k) :
    ((k:ℝ) - i) * log (factor p (2^(r-1)) (k-1)) ≤
        log (score p (2^(r-1)) k) - log (score p (2^(r-1)) i) ∧
    log (score p (2^(r-1)) k) - log (score p (2^(r-1)) i) ≤
        ((k:ℝ) - i) * log (factor p (2^(r-1)) i) := by
  have hw : 1 < (2 : ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  have h := SignFiberCenter.ratio_bounds hp hw i (k-i)
  rw [Nat.add_sub_of_le hik] at h
  have h₁ := log_le_log (pow_pos (factor_pos p hw _) _) h.1
  have h₂ := log_le_log (div_pos (score_pos p hw _) (score_pos p hw _)) h.2
  rw [log_pow, Nat.cast_sub hik, log_div (score_pos p hw _).ne' (score_pos p hw _).ne'] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The first index at or below level one for each normalization. -/
theorem Scale.integer_width (h : Scale p c) (ha : Power A a) (hb : Power B b)
    (hab : b < a) (hm : Cross p A m) (hn : Cross p B n) :
    Tendsto (fun r : ℕ => ((m r : ℝ) - n r) / log r) atTop (𝓝 ((a-b)/θ)) := by
  have h₁ : Tendsto (fun r : ℕ => log (factor p (2^(r-1)) (m r-1))) atTop (𝓝 (-θ)) := by
    refine (h.factor_limit ha hm (-1)).congr' (Eventually.of_forall fun r => ?_)
    rw [show shift (m r) (-1) = m r - 1 by unfold shift; omega]
  have h₂ : Tendsto (fun r : ℕ => log (factor p (2^(r-1)) (n r))) atTop (𝓝 (-θ)) := by
    simpa only [shift_zero] using h.factor_limit hb hn 0
  have h₃ := (ha.at_cross hm).sub (hb.at_cross hn)
  have hneg : -θ < 0 := neg_neg_of_pos theta_pos
  have lo := h₃.div h₁ hneg.ne
  have hi := h₃.div h₂ hneg.ne
  rw [show (-a - -b) / -θ = (a-b) / θ by ring] at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [ha.ordered hb hab hm hn, log_r.eventually_gt_atTop 0,
      h₁.eventually (gt_mem_nhds hneg), eventually_ge_atTop 2] with r hr hl hs he
    rw [Pi.div_apply, div_le_iff_of_neg hs, ← sub_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (bounds h.mono he hr).1 hl.le
  · filter_upwards [ha.ordered hb hab hm hn, log_r.eventually_gt_atTop 0,
      h₂.eventually (gt_mem_nhds hneg), eventually_ge_atTop 2] with r hr hl hs he
    rw [Pi.div_apply, le_div_iff_of_neg hs, ← sub_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (bounds h.mono he hr).2 hl.le

private theorem phase_small (hm : Cross p A m) :
    Tendsto (fun r : ℕ => ((m r : ℝ) - μ p A m r) / log r) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (log_r.const_div_atTop 1)
  · filter_upwards [hm, log_r.eventually_gt_atTop 0] with r hr hl
    exact div_nonneg (phase_mem hr).1 hl.le
  · filter_upwards [hm, log_r.eventually_gt_atTop 0] with r hr hl
    exact div_le_div_of_nonneg_right (phase_mem hr).2.le hl.le

/-- Two exact interpolated centers. No equidistribution of phases, quantitative
PNT, nor speed of convergence in the entry asymptotic is needed. -/
theorem Scale.width (h : Scale p c) (ha : Power A a) (hb : Power B b)
    (hab : b < a) (hm : Cross p A m) (hn : Cross p B n) :
    Tendsto (fun r : ℕ => (μ p A m r - μ p B n r) / log r) atTop (𝓝 ((a-b)/θ)) := by
  have ht := ((h.integer_width ha hb hab hm hn).sub (phase_small hm)).add (phase_small hn)
  rw [sub_zero, add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by ring)

end
end GrossCrossings.Directional.SignFiberGeneral
