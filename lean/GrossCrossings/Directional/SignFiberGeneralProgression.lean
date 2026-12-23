import GrossCrossings.Directional.SignFiberGeneralRate

/-!
# Two exact centers under the entry bound in the selected-prime theorem

The analytic prime-count theorem for a fixed union of residue classes is
not part of this file. Its required consequence is written as a bound on
the input entries, with the first entry numbered zero.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real SignFiberLocation SignFiberRounding SignFiberWindow
noncomputable section

variable {p m : ℕ → ℕ} {c a : ℝ} {A : ℕ → ℝ}

/-- Equation (2) of the selected-prime note. Primality is not required. -/
structure EntryBound (p : ℕ → ℕ) (c : ℝ) : Prop where
  mono : StrictMono p
  pos : ∀ i, 0 < p i
  cpos : 0 < c
  remainder : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
    |(p i : ℝ) / (c * ((i:ℝ)+1)) - log ((i:ℝ)+1)| ≤ C * G (i+1)

private def ratio (p : ℕ → ℕ) (c : ℝ) (i : ℕ) :=
  (p i : ℝ) / (c * ((i:ℝ)+1) * log ((i:ℝ)+1))

private theorem EntryBound.relative (h : EntryBound p c) :
    Tendsto (fun i => (ratio p c i - 1) * G (i+1)) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := h.remainder
  have hg := G_top.comp (tendsto_add_atTop_nat 1)
  have hl := log_r.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun i : ℕ => G (i+1)^2 / log ((i:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, G, one_mul, add_zero, Nat.cast_add, Nat.cast_one] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hl
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hb, hg.eventually_gt_atTop 0, eventually_gt_atTop 0] with i hi hi' hx
  have hg' : 0 < G (i+1) := hi'
  have hx' : 0 < (i:ℝ) := Nat.cast_pos.mpr hx
  have hl' := log_pos (show 1 < (i:ℝ)+1 by linarith)
  rw [Real.norm_eq_abs, ratio, div_mul_eq_div_div, div_sub_one hl'.ne', abs_mul, abs_div,
    abs_of_pos hl', abs_of_pos hg', div_mul_eq_mul_div, ← mul_div_assoc, sq, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi hg'.le) hl'.le

private theorem small_log_error {x : ℝ} (hx : 1/2 < x) : |log x| ≤ 2 * |x-1| := by
  have hp : 0 < x := by linarith
  have ht := one_sub_inv_le_log_of_pos hp
  have hb : x⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  have hu : 1 - x⁻¹ = (x-1)*x⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hp.ne', one_mul]
  rw [hu] at ht
  refine abs_le.mpr ⟨?_, ?_⟩
  · have ha := mul_le_mul_of_nonneg_right (neg_abs_le (x-1)) (inv_nonneg.mpr hp.le)
    linarith only [ht, ha, mul_le_mul_of_nonneg_left hb (abs_nonneg (x-1))]
  · linarith only [log_le_sub_one_of_pos hp, le_abs_self (x-1), abs_nonneg (x-1)]

theorem EntryBound.rate (h : EntryBound p c) : Rate p c := by
  have hg : Tendsto (fun i : ℕ => G (i+1)) atTop atTop := G_top.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (ratio p c) atTop (𝓝 1) := by
    have hu := (h.relative.div_atTop hg).add_const 1
    rw [zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with i hi
    rw [mul_div_cancel_right₀ _ hi.ne', sub_add_cancel]
  refine ⟨⟨h.mono,h.pos,h.cpos,?_⟩, ?_⟩
  · have hu := ht.const_mul c
    rw [mul_one] at hu
    refine hu.congr' (Eventually.of_forall fun i => ?_)
    rw [ratio, mul_assoc c, mul_comm c (((i:ℝ)+1)*_), div_mul_eq_div_div,
      mul_div_cancel₀ _ h.cpos.ne']
  · have hu := h.relative.abs.const_mul 2
    rw [abs_zero, mul_zero] at hu
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hi
    rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (small_log_error hi) (abs_nonneg _)

/-- The leading ratio also holds at the real interpolated center. -/
theorem Scale.interpolated_location (h : Scale p c) (ha : Power A a) (hm : Cross p A m) :
    Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / (μ p A m r * log (μ p A m r)))
      atTop (𝓝 (c*dStar)) := by
  have hx : Tendsto (fun r => (m r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (h.escape hm)
  have hu : Tendsto (fun r => (μ p A m r * log (μ p A m r)) / ((m r:ℝ)*log (m r)))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (SignFiberShift.translate_scale hx (-1)) tendsto_const_nhds ?_ ?_
    · filter_upwards [hm, hx.eventually_gt_atTop 2] with r hr hs
      have ht : 1 < (m r:ℝ) + -1 := by linarith
      have hb : (m r:ℝ) + -1 ≤ μ p A m r := (center_mem hr).1.le
      have hl := log_pos (show 1 < (m r:ℝ) by linarith)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul hb (log_le_log (zero_lt_one.trans ht) hb) (log_pos ht).le
        ((zero_lt_one.trans ht).le.trans hb)
    · filter_upwards [hm, hx.eventually_gt_atTop 2] with r hr hs
      have hb : 1 < μ p A m r := (show 1 < (m r:ℝ) - 1 by linarith).trans (center_mem hr).1
      have ht : μ p A m r ≤ m r := (center_mem hr).2
      have hl := log_pos (hb.trans_le ht)
      rw [div_le_iff₀ (by positivity), one_mul]
      exact mul_le_mul ht (log_le_log (zero_lt_one.trans hb) ht) (log_pos hb).le
        (Nat.cast_nonneg _)
  have ht := (h.location ha hm).div hu one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 1] with r hr
  exact div_div_div_cancel_right₀ (mul_pos (zero_lt_one.trans hr) (log_pos hr)).ne' _ _

/-- The complete position formula of §4 for the two product centers,
assuming only the entry estimate of §1. -/
theorem EntryBound.centers (h : EntryBound p c) :
    ∃ m n : ℕ → ℕ, Cross p full m ∧ Cross p edge n ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / (μ p full m r * log (μ p full m r)))
        atTop (𝓝 (c*dStar)) ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / (μ p edge n r * log (μ p edge n r)))
        atTop (𝓝 (c*dStar)) ∧
      Tendsto (fun r : ℕ => μ p full m r - μ p edge n r -
        ((3/2) * log r - log (8 * √(2/π))) / θ) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := full_power.exists_cross h.mono
  obtain ⟨n,hn⟩ := edge_power.exists_cross h.mono
  exact ⟨m,n,hm,hn,h.rate.toScale.interpolated_location full_power hm,
    h.rate.toScale.interpolated_location edge_power hn,h.rate.precision hm hn⟩

end
end GrossCrossings.Directional.SignFiberGeneral
