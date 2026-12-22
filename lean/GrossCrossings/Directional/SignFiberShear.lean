import GrossCrossings.Directional.SignFiberCDF
import GrossCrossings.Directional.SignFiberEdgeRatio

/-!
# Shear windows in the Haar model

H is a restricted factorial moment with the shear in a fixed interval
of length w. B is the corresponding moment with no shear restriction.
The two uniform moment estimates on [0,3] are analytic inputs. No
transfer of a discontinuous shear test to arithmetic data is assumed.
-/

namespace GrossCrossings.Directional.SignFiberShear

open Filter Real Set SignFiberClipped SignFiberCDF SignFiberEdgeRatio
open scoped Topology

/-- The common absolute error is small relative to the tail at two.
Both estimates use the same cutoff coordinate. -/
structure Estimates (r : ℕ → ℕ) (Q ε : ℕ → ℝ) (H B : ℕ → ℝ → ℝ) (w : ℝ) : Prop where
  weight : w ∈ Icc (0 : ℝ) 1
  grows : Tendsto r atTop atTop
  pos : ∀ᶠ n in atTop, 0 < Q n
  small : Tendsto (fun n => ε n / scale (r n) (Q n)) atTop (𝓝 0)
  restricted : ∀ᶠ n in atTop, ∀ a ∈ Icc (0 : ℝ) 3,
    |H n a - w * Q n * K (r n) a| ≤ ε n
  total : ∀ᶠ n in atTop, ∀ a ∈ Icc (0 : ℝ) 3,
    |B n a - Q n * K (r n) a| ≤ ε n

variable {r : ℕ → ℕ} {Q ε : ℕ → ℝ} {H B : ℕ → ℝ → ℝ} {w : ℝ}

private theorem small_error (h : Estimates r Q ε H B w) {E R : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, |E n| ≤ ε n)
    (hle : ∀ᶠ n in atTop, scale (r n) (Q n) ≤ R n) :
    Tendsto (fun n => E n / R n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h.small
  filter_upwards [h.grows.eventually (eventually_gt_atTop 3), h.pos, he, hle]
    with n hn hq hen hln
  have hs := scale_pos hn hq
  have hp := hs.trans_le hln
  simp only [Function.comp_apply, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hen hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hen) hs hln)

private theorem scale_le (h : Estimates r Q ε H B w) :
    ∀ᶠ n in atTop, scale (r n) (Q n) ≤ Q n := by
  filter_upwards [h.grows.eventually_ge_atTop 6, h.pos] with n hn hq
  have hr : (6 : ℝ) ≤ r n := by exact_mod_cast hn
  have hk := (clipped_bounds (show 3 < r n by omega) (by norm_num : (0 : ℝ) ≤ 2)).1
  rw [F_of_two_le le_rfl] at hk
  have hu : (r n : ℝ) / ((r n : ℝ) - 3) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < (r n : ℝ) - 3)]
    linarith
  exact mul_le_of_le_one_right hq.le (by linarith)

private theorem cdf_term (h : Estimates r Q ε H B w) {a v : ℝ} {D : ℕ → ℝ} (ha : 0 ≤ a)
    (he : ∀ᶠ n in atTop, |D n - v * Q n * K (r n) a| ≤ ε n) :
    Tendsto (fun n => D n / Q n) atTop (𝓝 (v * F a)) := by
  have hk : Tendsto (fun n => K (r n) a) atTop (𝓝 (F a)) := by
    rw [F_eq_integral ha]
    exact (K_tendstoUniformlyOn.tendsto_at (show a ∈ Ici (0 : ℝ) from ha)).comp h.grows
  have e := small_error h (E := fun n => D n - v * Q n * K (r n) a) he (scale_le h)
  have hl := e.add (hk.const_mul v)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [h.pos] with n hn
  field_simp
  ring

private theorem base_limit (h : Estimates r Q ε H B w) :
    Tendsto (fun n => B n 2 / Q n) atTop (𝓝 1) := by
  have hb := h.total.mono fun _ hn => hn 2 (by norm_num [mem_Icc])
  simpa only [one_mul, F_of_two_le le_rfl] using
    cdf_term h (D := fun n => B n 2) (v := 1) (by norm_num : (0 : ℝ) ≤ 2)
      (by simpa only [one_mul] using hb)

/-- The shear and the length below diameter two factor in the limit. -/
theorem shear_cdf (h : Estimates r Q ε H B w) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun n => H n a / B n 2) atTop (𝓝 (w * F a)) := by
  have ha' : a ∈ Icc (0 : ℝ) 3 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  have hn := cdf_term h (v := w) (D := fun n => H n a) ha.1
    (h.restricted.mono fun _ he => he a ha')
  have hl := hn.div (base_limit h) one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards [h.pos] with n hq
  exact div_div_div_cancel_right₀ hq.ne' _ _

/-- Each fixed logarithmic displacement eventually stays inside [0,3]. -/
theorem cut_mem (hr : Tendsto r atTop atTop) (t : ℝ) :
    ∀ᶠ n in atTop, cut (r n) t ∈ Icc (0 : ℝ) 3 := by
  have hd : Tendsto (fun n => (r n : ℝ) - 3) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-3 : ℝ) (tendsto_natCast_atTop_atTop.comp hr)
  have hl : Tendsto (fun n => cut (r n) t) atTop (𝓝 2) := by
    have he : Tendsto Real.exp (𝓝 0) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt
    simpa [cut, Function.comp_apply] using
      (he.comp ((tendsto_const_nhds (x := t)).div_atTop hd)).const_mul 2
  exact hl.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

private theorem base_edge (h : Estimates r Q ε H B w) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 3) :
    Tendsto (fun n => (B n a - Q n * K (r n) a) / scale (r n) (Q n))
      atTop (𝓝 0) :=
  small_error h (h.total.mono fun _ he => he a ha) (Eventually.of_forall fun _ => le_rfl)

private theorem restricted_edge (h : Estimates r Q ε H B w) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ Icc (0 : ℝ) 3) :
    Tendsto (fun n => (H n (x n) - w * Q n * K (r n) (x n)) / scale (r n) (Q n))
      atTop (𝓝 0) := by
  apply small_error h _ (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [h.restricted, hx] with n he hxn
  exact he _ hxn

/-- Both conditioning intervals have positive mass for large indices. -/
theorem denominators_pos (h : Estimates r Q ε H B w) :
    ∀ᶠ n in atTop, 0 < B n 2 ∧ 0 < B n 3 - B n 2 := by
  have h₁ := (base_limit h).eventually (lt_mem_nhds zero_lt_one)
  have h₂ := edge_den_pos (B := B) h.grows h.pos
    (base_edge h (a := 2) (by norm_num [mem_Icc])) (base_edge h (a := 3) (by norm_num [mem_Icc]))
  filter_upwards [h.pos, h₁, h₂] with n hq hn hd
  exact ⟨(div_pos_iff_of_pos_right hq).mp hn, hd⟩

/-- On the upper edge the shear window retains its full length factor,
including for a zero-length window. -/
theorem shear_edge (h : Estimates r Q ε H B w) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (H n 3 - H n (cut (r n) t)) / (B n 3 - B n 2))
      atTop (𝓝 (w * exp (-t))) := by
  have hb := edge_den_limit (B := B) h.grows h.pos
    (base_edge h (a := 2) (by norm_num [mem_Icc])) (base_edge h (a := 3) (by norm_num [mem_Icc]))
  have h₃ := restricted_edge h (x := fun _ => 3)
    (Eventually.of_forall fun _ => by norm_num [mem_Icc])
  have ha := restricted_edge h (cut_mem h.grows t)
  have hm := edge_increment (B := fun n a => Q n * K (r n) a) ht h.grows h.pos
    (by simp only [sub_self, zero_div]; exact tendsto_const_nhds)
    (by simp only [sub_self, zero_div]; exact tendsto_const_nhds)
  have hu := (h₃.sub ha).add (hm.const_mul w)
  rw [sub_zero, zero_add] at hu
  have hn : Tendsto (fun n => (H n 3 - H n (cut (r n) t)) / scale (r n) (Q n))
      atTop (𝓝 (w * exp (-t))) := by
    apply hu.congr'
    exact Eventually.of_forall fun n => by dsimp only; ring
  have hl := hn.div hb one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards [h.grows.eventually (eventually_gt_atTop 3), h.pos] with n hnr hq
  exact div_div_div_cancel_right₀ (scale_pos hnr hq).ne' _ _

end GrossCrossings.Directional.SignFiberShear
