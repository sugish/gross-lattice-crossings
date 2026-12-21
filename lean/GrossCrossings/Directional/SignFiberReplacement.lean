import GrossCrossings.Directional.SignTransition
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjusting the last two factors of the finite product

For a change of input from p to q, the exact multiplier is
`adjust ((w-1)/(p+1)) ((q+1)/(p+1))`. Both arguments can vary.
No assertion about the supply of primes is needed in this real calculation.
-/

namespace GrossCrossings.Directional.SignFiberReplacement

open Filter Topology

noncomputable def adjust (d x : ℝ) : ℝ := (1 + d / x) / (1 + d)

noncomputable def scale (d R : ℝ) : ℝ := d * Real.sqrt R / (1 + d - Real.sqrt R)

variable {d R B x y t : ℝ}

/-- Exact change in one score factor, retaining both shifts by one. -/
theorem factor_ratio {p q w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 1 ≤ w) :
    ((q+w) / (2*(q+1))) / ((p+w) / (2*(p+1))) =
      adjust ((w-1)/(p+1)) ((q+1)/(p+1)) := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have h : 1 + (w-1)/(p+1) = (p+w)/(p+1) := by
    field_simp
    ring
  unfold adjust
  rw [h]
  field_simp
  ring

private theorem denominator_pos (hd : 0 < d) (hR : R < (1+d)^2) :
    0 < 1 + d - Real.sqrt R :=
  sub_pos.mpr ((Real.sqrt_lt' (by positivity)).mpr hR)

theorem scale_ge_one (hd : 0 < d) (hR : 1 ≤ R) (hcap : R < (1+d)^2) :
    1 ≤ scale d R := by
  have hs : 1 ≤ Real.sqrt R :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hR)
  unfold scale
  rw [le_div_iff₀ (denominator_pos hd hcap)]
  linarith [mul_le_mul_of_nonneg_left hs hd.le]

theorem scale_mono (hd : 0 < d) (hRB : R ≤ B) (hB : B < (1+d)^2) :
    scale d R ≤ scale d B := by
  have hs := Real.sqrt_le_sqrt hRB
  unfold scale
  rw [div_le_div_iff₀ (denominator_pos hd (hRB.trans_lt hB)) (denominator_pos hd hB)]
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ d*(1+d) by positivity)]

theorem normalize (hd : 0 < d) (hR : 1 ≤ R) (hcap : R < (1+d)^2) :
    R * adjust d (scale d R) ^ 2 = 1 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hp
  have hu := denominator_pos hd hcap
  have h : adjust d (scale d R) = 1 / Real.sqrt R := by
    unfold adjust scale
    field_simp
    ring
  rw [h, div_pow, Real.sq_sqrt hp.le, one_pow, mul_one_div, div_self hp.ne']

/-- One bound for all ratios up to any fixed cap below the square. -/
theorem exists_scale (hd : 0 < d) (hR : 1 ≤ R) (hRB : R ≤ B)
    (hB : B < (1+d)^2) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ scale d B ∧ R * ((1 + d/t)/(1+d))^2 = 1 :=
  ⟨scale d R, scale_ge_one hd hR (hRB.trans_lt hB), scale_mono hd hRB hB,
    normalize hd hR (hRB.trans_lt hB)⟩

/-- The upper ratio required at the entropy root is strictly inside a
larger explicit admissible interval. -/
theorem root_margin (hd : 0 < d) (he : SignTransition.f d = Real.log 2) :
    2 < (1+d)^3 ∧ 2/(1+d) < 25/16 ∧ (25:ℝ)/16 < (1+d)^2 ∧
    scale d (25/16) ≤ 9 := by
  obtain ⟨D, _, _, hu, hl, _, _⟩ := SignTransition.root
  have hd' : 29381 / 100000 < d := (hu d hd he).symm ▸ hl
  have h1 : (129 : ℝ)/100 < 1+d := by linarith
  have h3 := pow_lt_pow_left₀ h1 (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hcap : (25:ℝ)/16 < (1+d)^2 := by linarith
  refine ⟨by linarith, (div_lt_iff₀ (by positivity)).mpr (by linarith), hcap, ?_⟩
  have hs : Real.sqrt (25/16) ≤ 5/4 := Real.sqrt_le_iff.mpr (by norm_num)
  unfold scale
  rw [div_le_iff₀ (denominator_pos hd hcap)]
  linarith [mul_le_mul_of_nonneg_left hs hd.le]

theorem root_replacement (hd : 0 < d) (he : SignTransition.f d = Real.log 2)
    (hR : 1 ≤ R) (hc : R ≤ 25/16) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 9 ∧ R * ((1+d/t)/(1+d))^2 = 1 := by
  obtain ⟨_, _, hb, hs⟩ := root_margin hd he
  obtain ⟨t, ht, ht', h⟩ := exists_scale hd hR hc hb
  exact ⟨t, ht, ht'.trans hs, h⟩

/-- The entropy root and the full replacement range, with no externally
supplied numerical bound. -/
theorem at_root :
    ∃ d : ℝ, 0 < d ∧ SignTransition.f d = Real.log 2 ∧ 2 < (1+d)^3 ∧
      ∀ R : ℝ, 1 ≤ R → R ≤ 2/(1+d) →
        ∃ t : ℝ, 1 ≤ t ∧ t ≤ 9 ∧ R * ((1+d/t)/(1+d))^2 = 1 := by
  obtain ⟨d, hd, he, _⟩ := SignTransition.root
  obtain ⟨hc, hb, _⟩ := root_margin hd he
  exact ⟨d, hd, he, hc, fun _ hR h => root_replacement hd he hR (h.trans hb.le)⟩

private theorem adjust_unit (hd : 0 ≤ d) (hx : 1 ≤ x) :
    |adjust d x| ≤ 1 := by
  have hx' := zero_lt_one.trans_le hx
  unfold adjust
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith [div_le_self hd hx]

private theorem adjust_param {a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hx : 1 ≤ x) :
    |adjust a x - adjust d x| ≤ |a-d| := by
  have hx' := zero_lt_one.trans_le hx
  have h : adjust a x - adjust d x = (a-d)*(1/x - 1)/((1+a)*(1+d)) := by
    unfold adjust
    field_simp
    ring
  have h1 : |1/x-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1) hx,
      (show 0 < 1/x by positivity)]
  rw [h, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (1+a)*(1+d))]
  exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (by linarith) (by linarith))).trans (mul_le_of_le_one_right (abs_nonneg _) h1)

private theorem adjust_arg (hd : 0 ≤ d) (hx : 1 ≤ x) (ht : 1 ≤ t) :
    |adjust d x - adjust d t| ≤ |x-t| := by
  have hx' := zero_lt_one.trans_le hx
  have ht' := zero_lt_one.trans_le ht
  have h : adjust d x - adjust d t = (d/(1+d))*(t-x)/(x*t) := by
    unfold adjust
    field_simp
    ring
  have h1 : d/(1+d) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [h, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ d/(1+d)),
    abs_of_pos (by positivity : 0 < x*t), abs_sub_comm t x]
  exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hx ht)).trans
    (mul_le_of_le_one_left (abs_nonneg _) h1)

theorem adjust_error {a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hx : 1 ≤ x) (ht : 1 ≤ t) :
    |adjust a x - adjust d t| ≤ |a-d| + |x-t| :=
  (abs_sub_le _ (adjust d x) _).trans
    (add_le_add (adjust_param hd ha hx) (adjust_arg hd hx ht))

/-- Uniform error for two independently rounded arguments and two
independently perturbed parameters. -/
theorem rounding {a b : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : 1 ≤ t) (hR : 0 ≤ R) (hRB : R ≤ B)
    (he : R * adjust d t ^ 2 = 1) :
    |R * adjust a x * adjust b y - 1| ≤
      B * (|a-d| + |x-t| + (|b-d| + |y-t|)) := by
  have h : R * adjust a x * adjust b y - 1 =
      R * ((adjust a x - adjust d t) * adjust b y +
           adjust d t * (adjust b y - adjust d t)) := by
    rw [← he]
    ring
  rw [h, abs_mul, abs_of_nonneg hR]
  refine mul_le_mul hRB ?_ (abs_nonneg _) (hR.trans hRB)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (adjust_unit hb hy)).trans
      (adjust_error hd ha hx ht))
    ((mul_le_of_le_one_left (abs_nonneg _) (adjust_unit hd ht)).trans
      (adjust_error hd hb hy ht))

/-- The required scale may oscillate. Convergence of the two rounding
errors is sufficient, even without a limit for the initial ratios. -/
theorem tendsto_adjusted {r a b x y : ℕ → ℝ}
    (hd : 0 < d) (hB : B < (1+d)^2)
    (hr : ∀ᶠ n in atTop, 1 ≤ r n ∧ r n ≤ B)
    (hx : ∀ᶠ n in atTop, 1 ≤ x n) (hy : ∀ᶠ n in atTop, 1 ≤ y n)
    (ha : Tendsto a atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 d))
    (hxe : Tendsto (fun n => x n - scale d (r n)) atTop (𝓝 0))
    (hye : Tendsto (fun n => y n - scale d (r n)) atTop (𝓝 0)) :
    Tendsto (fun n => r n * adjust (a n) (x n) * adjust (b n) (y n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have h0 : Tendsto (fun n => B * (|a n - d| + |x n - scale d (r n)| +
      (|b n - d| + |y n - scale d (r n)|))) atTop (𝓝 0) := by
    have hl := ((ha.sub_const d).abs.add hxe.abs).add ((hb.sub_const d).abs.add hye.abs)
    simpa using hl.const_mul B
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h0
  filter_upwards [hr, hx, hy, ha.eventually (lt_mem_nhds hd),
      hb.eventually (lt_mem_nhds hd)] with n hri hxi hyi hai hbi
  have hcap := hri.2.trans_lt hB
  exact rounding hd.le hai.le hbi.le hxi hyi (scale_ge_one hd hri.1 hcap)
    (zero_le_one.trans hri.1) hri.2 (normalize hd hri.1 hcap)

end GrossCrossings.Directional.SignFiberReplacement
