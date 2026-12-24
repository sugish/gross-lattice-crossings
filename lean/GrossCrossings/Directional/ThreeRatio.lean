import GrossCrossings.Directional.ThreeSampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The logarithmic sample-size obstruction

This is the passage from the finite inequality of ThreeSampling to (9)
of the selection argument. The asymptotic rates of two consecutive
factorial moments, taken on the same finite sample, are hypotheses.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeRatio

open ThreeSampling Filter Real
open scoped Topology

/-- Taking logs of the finite lower bound for the witnessing score. -/
theorem log_obstruction {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {Y : Ω → ℕ}
    {r : ℕ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (hw : ∀ i, c / p ≤ w i)
    (hr : 0 < F w Y r) (hs : 0 < F w Y (r+1)) :
    (r : ℝ) * (log (F w Y (r+1)) - log (F w Y r)) -
      log (F w Y r) + log c ≤ log p := by
  have bound := ThreeSampling.lower (div_pos hc hp) hw (div_pos hs hr).le hr
    (div_mul_cancel₀ (F w Y (r+1)) hr.ne').le
  have h := log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity), log_div hc.ne' hp.ne',
    log_pow, log_div hs.ne' hr.ne'] at h
  linarith only [h]

variable {ι : Type*} {l : Filter ι} {m : ι → ℝ} {r : ι → ℕ}

/-- A finite positive limit for 2^r/(2m log m) locates the order.
This convention also avoids any truncation in natural subtraction. -/
theorem order_limit {x : ℝ} (hm : Tendsto m l atTop) (hx : 0 < x)
    (hxlim : Tendsto (fun i => (2 : ℝ) ^ r i / (2 * m i * log (m i))) l (𝓝 x)) :
    Tendsto (fun i => (r i : ℝ) / log (m i)) l (𝓝 (1 / log 2)) := by
  have ht := tendsto_log_atTop.comp hm
  have hlog : Tendsto (fun i => log (log (m i)) / log (m i)) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hlim := (((((hxlim.log hx.ne').div_atTop ht).add
    (ht.const_div_atTop (log 2))).add_const 1).add hlog).div_const (log 2)
  simp only [zero_add, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 1)] with i hi
  have hmi : 0 < m i := zero_lt_one.trans hi
  have hli := log_pos hi
  simp only [Function.comp_apply]
  rw [log_div (by positivity) (by positivity), log_pow,
    log_mul (by positivity) hli.ne', log_mul (by positivity) hmi.ne']
  field_simp
  ring

/-- The lower bound for log p divided by m log m tends to one. -/
theorem rate_limit {a b : ι → ℝ} {c g : ℝ}
    (hm : Tendsto m l atTop)
    (hr : Tendsto (fun i => (r i : ℝ) / log (m i)) l (𝓝 (1 / log 2)))
    (ha : Tendsto (fun i => a i / m i) l (𝓝 g))
    (hb : Tendsto (fun i => b i / m i) l (𝓝 (g + log 2))) :
    Tendsto (fun i => ((r i : ℝ) * (b i - a i) - a i + c) /
      (m i * log (m i))) l (𝓝 1) := by
  have ht := tendsto_log_atTop.comp hm
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hlim := (hr.mul (hb.sub ha)).sub ((ha.sub (hm.const_div_atTop c)).div_atTop ht)
  rw [add_sub_cancel_left, one_div, inv_mul_cancel₀ htwo.ne', sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 1)] with i hi
  have hmi : 0 < m i := zero_lt_one.trans hi
  have hli := log_pos hi
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Equation (9) in quantified form. The sample space may vary with i.
The positive fixed constant c controls the minimum mass c/p.
The real number g is the rate at order r, with a log 2 increase at
the next order. No perfect-score probability is required. -/
theorem sample_size {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {w : (i : ι) → Ω i → ℝ} {Y : (i : ι) → Ω i → ℕ}
    {p : ι → ℝ} {c x g : ℝ}
    (hc : 0 < c) (hm : Tendsto m l atTop) (hx : 0 < x)
    (hxlim : Tendsto (fun i => (2 : ℝ) ^ r i / (2 * m i * log (m i))) l (𝓝 x))
    (hpos : ∀ᶠ i in l, 0 < p i ∧ (∀ j, c / p i ≤ w i j) ∧
      0 < F (w i) (Y i) (r i) ∧ 0 < F (w i) (Y i) (r i + 1))
    (ha : Tendsto (fun i => log (F (w i) (Y i) (r i)) / m i) l (𝓝 g))
    (hb : Tendsto (fun i => log (F (w i) (Y i) (r i + 1)) / m i) l (𝓝 (g + log 2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (1 - ε) * (m i * log (m i)) ≤ log (p i) := by
  intro ε hε
  have hl := rate_limit (c := log c) hm (order_limit hm hx hxlim) ha hb
  have hlo := hl.eventually (lt_mem_nhds (show 1 - ε < (1 : ℝ) by linarith))
  filter_upwards [hpos, hm.eventually (eventually_gt_atTop 1), hlo] with i hi hmi hbound
  obtain ⟨hp, hw, hf, hs⟩ := hi
  have hscale := mul_pos (zero_lt_one.trans hmi) (log_pos hmi)
  exact ((lt_div_iff₀ hscale).mp hbound).le.trans (log_obstruction hc hp hw hf hs)

end GrossCrossings.Directional.ThreeRatio
