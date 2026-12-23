import GrossCrossings.Directional.SignFiberGeneral

/-!
# Crossings after a change of normalization

An eventually positive multiplier of size r^(a+o(1)) preserves the leading
position and every fixed-step slope. The precise multiplier is retained in
the interpolation and in the rounded-window law.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Finset Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow
noncomputable section

variable {p m : ℕ → ℕ} {c a : ℝ} {A : ℕ → ℝ}

structure Power (A : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ r in atTop, 0 < A r
  rate : Tendsto (fun r : ℕ => log (A r) / log r) atTop (𝓝 a)

def U (p : ℕ → ℕ) (A : ℕ → ℝ) (r i : ℕ) := A r * score p (2^(r-1)) i

def Cross (p : ℕ → ℕ) (A : ℕ → ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ᶠ r in atTop, IsCrossing (U p A r) (m r)

def μ (p : ℕ → ℕ) (A : ℕ → ℝ) (m : ℕ → ℕ) (r : ℕ) := center (U p A r) (m r)

theorem log_r : Tendsto (fun r : ℕ => log (r:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem small_log : Tendsto (fun r : ℕ => log (r:ℝ) / r) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem hw {r : ℕ} (hr : 2 ≤ r) : 1 < (2 : ℝ)^(r-1) :=
  one_lt_pow₀ (by norm_num) (by omega)

theorem Power.starts (ha : Power A a) (p : ℕ → ℕ) :
    ∀ᶠ r in atTop, 1 < U p A r 1 := by
  have h₀ := ha.rate.mul small_log
  rw [mul_zero] at h₀
  have ht := (h₀.add (tendsto_const_nhds (x := log 2))).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (log 2 + log (2 * ((p 0 : ℝ)+1))))
  rw [zero_add, sub_zero] at ht
  filter_upwards [ha.pos, ht.eventually (lt_mem_nhds (log_pos (by norm_num : (1:ℝ) < 2))),
    eventually_gt_atTop 1] with r hr he hr'
  have hn : 1 < (r:ℝ) := by exact_mod_cast hr'
  have hn' := zero_lt_one.trans hn
  have hl := log_pos hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ hl.ne'] at he
  have hb : 2 * ((p 0 : ℝ) + 1) < A r * 2 ^ (r - 1) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul hr.ne' (by positivity), log_pow, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp at he
    linarith
  simp only [U, score, prod_range_one, factor, ← mul_div_assoc]
  rw [one_lt_div (by positivity)]
  exact hb.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)

theorem Power.unique (ha : Power A a) (hp : StrictMono p) :
    ∀ᶠ r in atTop, ∃! i, IsCrossing (U p A r) i := by
  filter_upwards [ha.pos, ha.starts p, eventually_ge_atTop 2] with r hr hs hr'
  exact existsUnique_scaled hp (hw hr') hr hs

theorem Power.exists_cross (ha : Power A a) (hp : StrictMono p) :
    ∃ m, Cross p A m := by
  obtain ⟨r₀, hr₀⟩ := (ha.unique hp).exists_forall_of_atTop
  have hall (r : ℕ) : ∃ i, r₀ ≤ r → IsCrossing (U p A r) i := by
    by_cases hr : r₀ ≤ r
    · exact ⟨(hr₀ r hr).exists.choose, fun _ => (hr₀ r hr).exists.choose_spec⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose m hm using hall
  exact ⟨m, eventually_atTop.2 ⟨r₀, hm⟩⟩

private theorem Scale.early (h : Scale p c) :
    ∀ᶠ r in atTop, (p (r-1) : ℝ) + 2 < 2 ^ (r-1) := by
  have hc := h.cpos
  have ht := (h.asymp.comp (tendsto_sub_atTop_nat 1)).eventually
    (gt_mem_nhds (lt_add_one c))
  have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).const_mul (c+1)
  have h₂ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 2
  have hb := h₁.add h₂
  rw [mul_zero, zero_add] at hb
  filter_upwards [ht, hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop 1] with r ht' hb' hr
  have hr' : 1 < (r:ℝ) := by exact_mod_cast hr
  have hl := log_pos hr'
  rw [Function.comp_apply, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel,
    div_lt_iff₀ (by positivity)] at ht'
  have h₃ : (p (r-1) : ℝ) < (c+1) * r^2 := by
    apply ht'.trans_le
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (zero_lt_one.trans hr')).trans
        (sub_le_self _ zero_le_one)) (by positivity)) (by positivity)
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by positivity),
    show (2:ℝ)^r = 2^(r-1) * 2 from by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]]
    at hb'
  linarith

/-- Even a slowly decaying multiplier cannot move the crossing below r. -/
theorem Scale.beyond (h : Scale p c) (hm : Cross p A m) :
    ∀ᶠ r in atTop, r ≤ m r := by
  filter_upwards [h.early, hm, eventually_ge_atTop 2] with r he hh hr
  have hs := hh.two_le
  have hb := (hh.before (m r-1) (by omega) (by omega)).trans_le
    (previous_bound (p := p) (m := m r) (a := A r) (hw hr) (by omega) hh.upper)
  rw [lt_div_iff₀ (by positivity)] at hb
  by_contra! hlt
  have hp : (p (m r-1):ℝ) ≤ p (r-1) := Nat.cast_le.mpr (h.mono.monotone (by omega))
  linarith

theorem Scale.escape (h : Scale p c) (hm : Cross p A m) : Tendsto m atTop atTop :=
  tendsto_atTop_mono' atTop (h.beyond hm) tendsto_id

/-- Logarithm of the exact, unscaled score on the scale log r. -/
theorem Power.at_cross (ha : Power A a) (hm : Cross p A m) :
    Tendsto (fun r : ℕ => log (score p (2^(r-1)) (m r)) / log r) atTop (𝓝 (-a)) := by
  have hv : Tendsto (fun r : ℕ => log (U p A r (m r)) / log r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (log_r.const_div_atTop (log (1/2))) tendsto_const_nhds ?_ ?_
    · filter_upwards [hm, log_r.eventually_gt_atTop 0] with r h hl
      exact div_le_div_of_nonneg_right (log_le_log (by norm_num) h.lower.le) hl.le
    · filter_upwards [hm, log_r.eventually_gt_atTop 0] with r h hl
      exact div_nonpos_of_nonpos_of_nonneg (crossing_log_nonpos h) hl.le
  have ht := hv.sub ha.rate
  rw [zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [ha.pos, eventually_ge_atTop 2] with r hr he
  rw [U, log_mul hr.ne' (score_pos p (hw he) _).ne', ← sub_div, add_sub_cancel_left]

theorem Scale.location (h : Scale p c) (ha : Power A a) (hm : Cross p A m) :
    Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((m r : ℝ) * log (m r))) atTop (𝓝 (c*dStar)) := by
  have hlog : Tendsto (fun r : ℕ => log r / (m r:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ small_log
    · filter_upwards [log_r.eventually_gt_atTop 0] with r hr
      exact div_nonneg hr.le (Nat.cast_nonneg _)
    · filter_upwards [h.beyond hm, log_r.eventually_gt_atTop 0, eventually_gt_atTop 0]
        with r hr hl hr'
      exact div_le_div_of_nonneg_left hl.le (Nat.cast_pos.mpr hr') (Nat.cast_le.mpr hr)
  have ht := ((ha.at_cross hm).mul hlog).add_const (log 2)
  rw [mul_zero, zero_add] at ht
  refine h.locate (u := fun r => (2:ℝ)^(r-1)) (h.escape hm)
    (Eventually.of_forall fun _ => by positivity) (ht.congr' ?_)
  filter_upwards [hm, log_r.eventually_gt_atTop 0, eventually_ge_atTop 2] with r hh hl hr
  rw [← mul_div_assoc, div_mul_cancel₀ _ hl.ne', log_normalization (hw hr)
    (show 0 < m r by have := hh.two_le; omega)]

end
end GrossCrossings.Directional.SignFiberGeneral
