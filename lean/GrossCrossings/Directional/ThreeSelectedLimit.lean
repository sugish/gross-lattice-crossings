import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Transfer of a two-term law to a selected sample

Here A denotes the ordinary contribution, B the exceptional scale without
its fixed coefficient k, and H the independent reference moment. The input
rates for A and B and the estimate for H are external to this transfer.
The argument never compares A and B by a strict rate gap at criticality.
-/

namespace GrossCrossings.Directional.ThreeSelectedLimit

open Real Filter Topology

noncomputable section

variable {ι : Type*} {l : Filter ι} {m A B F G H : ι → ℝ} {g a b k : ℝ}

/-- The mixed error O(exp(-c m)) + o(B), with c strictly positive. -/
def Mixed (l : Filter ι) (m B F G : ι → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ι → ℝ, Tendsto ε l (𝓝 0) ∧
    ∀ᶠ i in l, 0 ≤ ε i ∧ |F i - G i| ≤ C * exp (-c * m i) + ε i * B i

/-- Combining the discrepancy with the reference approximation preserves
both error scales. The new exponential rate is the smaller of the two. -/
theorem trans (hm : Tendsto m l atTop) (hF : Mixed l m B F H)
    (hH : Mixed l m B H G) : Mixed l m B F G := by
  obtain ⟨c, hc, C, hC, ε, he, he'⟩ := hF
  obtain ⟨d, hd, D, hD, η, hh, hh'⟩ := hH
  refine ⟨min c d, lt_min hc hd, C + D, add_nonneg hC hD, fun i => ε i + η i,
    by simpa only [add_zero] using he.add hh, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 0), he', hh'] with i hi he1 hh1
  refine ⟨add_nonneg he1.1 hh1.1, ?_⟩
  have hC' := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c d)) hi)) hC
  have hD' := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c d)) hi)) hD
  linarith only [abs_sub_le (F i) (H i) (G i), he1.2, hh1.2, hC', hD']

/-- A strict gap of logarithmic rates implies a vanishing ratio. -/
theorem ratio_zero (hm : Tendsto m l atTop) (hA : ∀ᶠ i in l, 0 < A i)
    (hB : ∀ᶠ i in l, 0 < B i) (ha : Tendsto (fun i => log (A i) / m i) l (𝓝 a))
    (hb : Tendsto (fun i => log (B i) / m i) l (𝓝 b)) (hab : a < b) :
    Tendsto (fun i => A i / B i) l (𝓝 0) := by
  have h := hm.atTop_mul_pos (sub_pos.mpr hab) (hb.sub ha)
  refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0), hA, hB] with i hi ai bi
  change exp (-(m i * (log (B i) / m i - log (A i) / m i))) = A i / B i
  rw [← sub_div, mul_div_cancel₀ _ hi.ne', neg_sub, ← log_div ai.ne' bi.ne',
    exp_log (div_pos ai bi)]

/-- A positive constant prefactor leaves a logarithmic rate unchanged. -/
theorem scale_rate (hm : Tendsto m l atTop) (hB : ∀ᶠ i in l, 0 < B i)
    (hb : Tendsto (fun i => log (B i) / m i) l (𝓝 b)) (hk : 0 < k) :
    Tendsto (fun i => log (k * B i) / m i) l (𝓝 b) := by
  have hc : Tendsto (fun i => log k / m i) l (𝓝 0) := tendsto_const_nhds.div_atTop hm
  have h := hc.add hb
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hB] with i hi
  rw [log_mul hk.ne' hi.ne', add_div]

/-- Relative accuracy at the combined scale, also when neither term
dominates the other and their ratio has no limit. -/
theorem relative (hm : Tendsto m l atTop) (hA : ∀ᶠ i in l, 0 < A i)
    (hB : ∀ᶠ i in l, 0 < B i) (ha : Tendsto (fun i => log (A i) / m i) l (𝓝 0))
    (hk : 0 < k) (hF : Mixed l m B F (fun i => A i + k * B i)) :
    Tendsto (fun i => F i / (A i + k * B i)) l (𝓝 1) := by
  obtain ⟨c, hc, C, hC, ε, he, he'⟩ := hF
  have hex : Tendsto (fun i => log (exp (-c * m i)) / m i) l (𝓝 (-c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    rw [log_exp, mul_div_cancel_right₀ _ hi.ne']
  have hr := ratio_zero hm (A := fun i => exp (-c * m i))
    (Eventually.of_forall fun i => exp_pos _) hA hex ha (neg_neg_of_pos hc)
  have hu : Tendsto (fun i => C * (exp (-c * m i) / A i) + ε i / k) l (𝓝 0) := by
    simpa only [mul_zero, zero_div, add_zero] using (hr.const_mul C).add (he.div_const k)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hA, hB, he'] with i ai bi hi
  have hd := add_pos ai (mul_pos hk bi)
  rw [Real.norm_eq_abs, div_sub_one hd.ne', abs_div, abs_of_pos hd]
  refine (div_le_div_of_nonneg_right hi.2 hd.le).trans ?_
  rw [add_div, ← mul_div_assoc]
  apply add_le_add
  · exact div_le_div_of_nonneg_left (mul_nonneg hC (exp_pos _).le) ai
      (le_add_of_nonneg_right (mul_pos hk bi).le)
  · rw [div_le_div_iff₀ hd hk]
    nlinarith only [mul_nonneg hi.1 ai.le]

/-- Taking the logarithm of a sum of two positive terms keeps the
larger exponential rate, including at equality. -/
theorem sum_rate (hm : Tendsto m l atTop) (hA : ∀ᶠ i in l, 0 < A i)
    (hB : ∀ᶠ i in l, 0 < B i) (ha : Tendsto (fun i => log (A i) / m i) l (𝓝 a))
    (hb : Tendsto (fun i => log (B i) / m i) l (𝓝 b)) :
    Tendsto (fun i => log (A i + B i) / m i) l (𝓝 (max a b)) := by
  have hl : Tendsto (fun i => log (max (A i) (B i)) / m i) l (𝓝 (max a b)) := by
    refine (ha.max hb).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0), hA, hB] with i hi ai bi
    rcases le_total (A i) (B i) with hab | hba
    · simp only [max_eq_right hab,
        max_eq_right (div_le_div_of_nonneg_right (log_le_log ai hab) hi.le)]
    · simp only [max_eq_left hba,
        max_eq_left (div_le_div_of_nonneg_right (log_le_log bi hba) hi.le)]
  have hp : ∀ᶠ i in l, 0 < max (A i) (B i) :=
    hA.mono fun i ai => ai.trans_le (le_max_left _ _)
  have hu := scale_rate hm hp hl (by norm_num : (0 : ℝ) < 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hm.eventually (eventually_ge_atTop 0), hp, hA, hB] with i hi pi ai bi
    exact div_le_div_of_nonneg_right (log_le_log pi (max_le
      (le_add_of_nonneg_right bi.le) (le_add_of_nonneg_left ai.le))) hi
  · filter_upwards [hm.eventually (eventually_ge_atTop 0), hA, hB] with i hi ai bi
    refine div_le_div_of_nonneg_right (log_le_log (add_pos ai bi) ?_) hi
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)

/-- A relative equivalent preserves a logarithmic rate. In particular
the selected moment is eventually positive without assuming it in advance. -/
theorem equivalent_rate (hm : Tendsto m l atTop) (hG : ∀ᶠ i in l, 0 < G i)
    (hg : Tendsto (fun i => log (G i) / m i) l (𝓝 g))
    (hr : Tendsto (fun i => F i / G i) l (𝓝 1)) :
    (∀ᶠ i in l, 0 < F i) ∧ Tendsto (fun i => log (F i) / m i) l (𝓝 g) := by
  have hp : ∀ᶠ i in l, 0 < F i := by
    filter_upwards [hG, hr.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with i hi h
    exact (div_pos_iff_of_pos_right hi).mp h
  refine ⟨hp, ?_⟩
  have hh := ((hr.log one_ne_zero).div_atTop hm).add hg
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hp, hG] with i fi gi
  rw [log_div fi.ne' gi.ne', ← add_div, sub_add_cancel]

/-- Transfer of (2) and the reference two-term approximation to the
selected moment. The rate for B is supplied separately by the arithmetic
asymptotics. At the critical value both terms are retained. -/
theorem selected {L : ℝ} (hm : Tendsto m l atTop) (hA : ∀ᶠ i in l, 0 < A i)
    (hB : ∀ᶠ i in l, 0 < B i) (ha : Tendsto (fun i => log (A i) / m i) l (𝓝 0))
    (hb : Tendsto (fun i => log (B i) / m i) l (𝓝 (log (L * exp 1 / 2))))
    (hk : 0 < k) (hF : Mixed l m B F H)
    (hH : Mixed l m B H (fun i => A i + k * B i)) :
    Mixed l m B F (fun i => A i + k * B i) ∧
    Tendsto (fun i => F i / (A i + k * B i)) l (𝓝 1) ∧
    (∀ᶠ i in l, 0 < F i) ∧
    Tendsto (fun i => log (F i) / m i) l (𝓝 (max 0 (log (L * exp 1 / 2)))) := by
  have hf := trans hm hF hH
  have hr := relative hm hA hB ha hk hf
  have hkb := hB.mono fun i bi => mul_pos hk bi
  refine ⟨hf, hr, equivalent_rate hm ?_ (sum_rate hm hA hkb ha (scale_rate hm hB hb hk)) hr⟩
  filter_upwards [hA, hkb] with i ai bi
  exact add_pos ai bi

/-- In the supercritical regime the unscaled exceptional contribution
alone recovers the exact coefficient, also after selection. -/
theorem supercritical {L : ℝ} (hm : Tendsto m l atTop) (hA : ∀ᶠ i in l, 0 < A i)
    (hB : ∀ᶠ i in l, 0 < B i) (ha : Tendsto (fun i => log (A i) / m i) l (𝓝 0))
    (hb : Tendsto (fun i => log (B i) / m i) l (𝓝 (log (L * exp 1 / 2))))
    (hL : 2 / exp 1 < L) (hk : 0 < k) (hF : Mixed l m B F H)
    (hH : Mixed l m B H (fun i => A i + k * B i)) :
    Tendsto (fun i => F i / B i) l (𝓝 k) := by
  have hg : 0 < log (L * exp 1 / 2) :=
    log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr
      ((div_lt_iff₀ (exp_pos _)).mp hL))
  have h := (relative hm hA hB ha hk (trans hm hF hH)).mul
    ((ratio_zero hm hA hB ha hb hg).add_const k)
  rw [zero_add, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hA, hB] with i ai bi
  have hd := add_pos ai (mul_pos hk bi)
  field_simp

private theorem split_error {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |x| ≤ a + b) :
    |min a (max (-a) x)| ≤ a ∧ |x - min a (max (-a) x)| ≤ b := by
  rw [abs_le] at h
  rw [abs_le, abs_le]
  rcases le_total x (-a) with h₁ | h₁
  · rw [max_eq_left h₁, min_eq_right (by linarith : -a ≤ a)]
    constructor <;> constructor <;> linarith
  rw [max_eq_right h₁]
  rcases le_total x a with h₂ | h₂
  · rw [min_eq_right h₂]
    constructor <;> constructor <;> linarith
  rw [min_eq_left h₂]
  constructor <;> constructor <;> linarith

/-- Literal additive form of (3). Clip the signed error to the
exponential budget. Its remainder divided by B tends to zero, so the
exceptional coefficient still tends to k. No relative size assumption
between the two main terms is used. -/
theorem expansion (hm : Tendsto m l atTop) (hB : ∀ᶠ i in l, 0 < B i)
    (hF : Mixed l m B F H) (hH : Mixed l m B H (fun i => A i + k * B i)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ u d : ι → ℝ, Tendsto d l (𝓝 k) ∧
      ∀ᶠ i in l, |u i| ≤ C * exp (-c * m i) ∧ F i = A i + u i + d i * B i := by
  obtain ⟨c, hc, C, hC, ε, he, he'⟩ := trans hm hF hH
  let D := fun i => F i - (A i + k * B i)
  let E := fun i => C * exp (-c * m i)
  let u := fun i => min (E i) (max (-E i) (D i))
  have hsplit : ∀ᶠ i in l, |u i| ≤ E i ∧ |D i - u i| ≤ ε i * B i := by
    filter_upwards [hB, he'] with i bi hi
    exact split_error (mul_nonneg hC (exp_pos _).le) (mul_nonneg hi.1 bi.le) hi.2
  refine ⟨c, hc, C, hC, u, fun i => k + (D i - u i) / B i, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hB, hsplit] with i bi hi
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos bi, div_le_iff₀ bi]
    exact hi.2
  · filter_upwards [hB, hsplit] with i bi hi
    refine ⟨hi.1, ?_⟩
    rw [add_mul, div_mul_cancel₀ _ bi.ne']
    unfold D
    ring

/-- In the supercritical range the reference equivalent by itself
suffices, since the ordinary term already has strictly smaller rate. -/
theorem supercritical_of_ratio {L : ℝ} (hm : Tendsto m l atTop) (hA : ∀ᶠ i in l, 0 < A i)
    (hB : ∀ᶠ i in l, 0 < B i) (ha : Tendsto (fun i => log (A i) / m i) l (𝓝 0))
    (hb : Tendsto (fun i => log (B i) / m i) l (𝓝 (log (L * exp 1 / 2))))
    (hL : 2 / exp 1 < L) (hk : 0 < k) (hF : Mixed l m B F H)
    (hH : Tendsto (fun i => H i / B i) l (𝓝 k)) :
    Tendsto (fun i => F i / B i) l (𝓝 k) := by
  have hg : 0 < log (L * exp 1 / 2) :=
    log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr
      ((div_lt_iff₀ (exp_pos _)).mp hL))
  have h := (hH.sub ((ratio_zero hm hA hB ha hb hg).add_const k)).abs
  rw [zero_add, sub_self, abs_zero] at h
  refine supercritical hm hA hB ha hb hL hk hF
    ⟨1, one_pos, 0, le_rfl, _, h, ?_⟩
  filter_upwards [hB] with i bi
  refine ⟨abs_nonneg _, ?_⟩
  rw [zero_mul, zero_add, ← div_le_iff₀ bi, ← abs_of_pos bi, ← abs_div, abs_of_pos bi,
    sub_div, add_div, mul_div_cancel_right₀ _ bi.ne']

end

end GrossCrossings.Directional.ThreeSelectedLimit
