import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The lower edge at 25

In the inverted coordinate w = -1/z, reflect the real coordinate to t ≥ 0
and write v for the height. The two sign classes have representatives
`(j + 12 m) w - 12 n`, normalized by the length of w, for j = 1 and 5.
We minimize over all integer shifts, including ties.
-/

namespace GrossCrossings.Directional.EdgeCusp

/-- Squared length relative to the squared length of the marking. -/
noncomputable def shift (j t v : ℝ) (m n : ℤ) : ℝ :=
  (((j + 12 * (m : ℝ)) * t - 12 * (n : ℝ)) ^ 2 + ((j + 12 * (m : ℝ)) * v) ^ 2) /
    (t ^ 2 + v ^ 2)

/-- The reduction from the unshifted squared length 25, before normalization. -/
def saving (t : ℝ) : ℝ := max 0 (max (120 * t - 144) (240 * t - 576))

private theorem far_shift {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 6) (hv : 7 ≤ v)
    {j : ℝ} {m : ℤ} (hm : 7 ≤ |j + 12 * (m : ℝ)|) (n : ℤ) :
    25 < shift j t v m n := by
  have hsq : 49 ≤ (j + 12 * (m : ℝ)) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hm]
  have ht2 : t ^ 2 ≤ 36 := by nlinarith
  have hv2 : 49 ≤ v ^ 2 := by nlinarith
  have hden : 0 < t ^ 2 + v ^ 2 := by linarith [sq_nonneg t]
  rw [shift, lt_div_iff₀ hden, mul_pow (j + 12 * (m : ℝ))]
  linarith only [ht2, hv2, mul_le_mul_of_nonneg_right hsq (sq_nonneg v),
    sq_nonneg ((j + 12 * (m : ℝ)) * t - 12 * (n : ℝ))]

/-- At height at least 7 the first class is minimized by the marking
exactly in the strip 0 ≤ t ≤ 6, assuming t is nonnegative. -/
theorem marking_iff {t v : ℝ} (ht : 0 ≤ t) (hv : 7 ≤ v) :
    IsLeast {r | ∃ m n : ℤ, shift 1 t v m n = r} 1 ↔ t ≤ 6 := by
  have hden : 0 < t ^ 2 + v ^ 2 := by nlinarith [sq_nonneg t]
  constructor
  · intro h
    have h1 : 1 ≤ shift 1 t v 0 1 := h.2 ⟨0, 1, rfl⟩
    rw [shift, le_div_iff₀ hden] at h1
    norm_num at h1
    linarith
  · intro ht'
    refine ⟨⟨0, 0, ?_⟩, ?_⟩
    · simp [shift, div_self hden.ne']
    · rintro _ ⟨m, n, rfl⟩
      by_cases hm : m = 0
      · subst m
        rw [shift, le_div_iff₀ hden]
        norm_num
        by_cases hn : n = 0
        · simp [hn]
        have h : 1 ≤ |(n : ℝ)| := by
          exact_mod_cast (show 1 ≤ |n| by simp only [abs_eq_max_neg]; omega)
        have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 12 by norm_num)
        have ha : t ≤ |t - 12 * (n : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (12 * (n : ℝ)) t
          rw [abs_mul, abs_of_nonneg ht, abs_sub_comm] at this
          norm_num at this
          linarith
        nlinarith [sq_abs (t - 12 * (n : ℝ))]
      · have h : 7 ≤ |1 + 12 * (m : ℝ)| := by
          exact_mod_cast (show 7 ≤ |1 + 12 * m| by simp only [abs_eq_max_neg]; omega)
        exact (by norm_num : (1 : ℝ) ≤ 25).trans (far_shift ht ht' hv h n).le

private theorem nearest_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 6) (n : ℤ) :
    25 * t ^ 2 - saving t ≤ (5 * t - 12 * (n : ℝ)) ^ 2 := by
  have h0 : 0 ≤ saving t := le_max_left _ _
  have h1 : 120 * t - 144 ≤ saving t := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 240 * t - 576 ≤ saving t := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_or_gt n 0 with hn | hn
  · have h : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith [sq_nonneg (n : ℝ)]
  by_cases h : n = 1
  · subst n; norm_num; linarith
  by_cases h' : n = 2
  · subst n; norm_num; linarith
  have h3 : 3 ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
  linarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
    (show 0 ≤ 12 * (n : ℝ) + 24 - 10 * t by linarith)]

/-- The minimizing shift in the second class is attained at m = 0,
with one of the three values 0, 1 or 2 for n. -/
theorem minimum {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 6) (hv : 7 ≤ v) :
    IsLeast {r | ∃ m n : ℤ, shift 5 t v m n = r} (25 - saving t / (t ^ 2 + v ^ 2)) := by
  have hden : 0 < t ^ 2 + v ^ 2 := by nlinarith [sq_nonneg t]
  constructor
  · have hit : ∃ n : ℤ, saving t = 25 * t ^ 2 - (5 * t - 12 * (n : ℝ)) ^ 2 := by
      unfold saving
      rcases max_choice 0 (max (120*t-144) (240*t-576)) with h | h
      · exact ⟨0, by rw [h]; push_cast; ring⟩
      rw [h]
      rcases max_choice (120*t-144) (240*t-576) with h' | h'
      · exact ⟨1, by rw [h']; push_cast; ring⟩
      · exact ⟨2, by rw [h']; push_cast; ring⟩
    obtain ⟨n, hn⟩ := hit
    refine ⟨0, n, ?_⟩
    rw [shift, hn]
    push_cast
    field_simp
    ring
  · rintro _ ⟨m, n, rfl⟩
    by_cases hm : m = 0
    · subst m
      rw [shift]
      push_cast
      field_simp
      linarith [nearest_bound ht ht' n]
    · have h : 7 ≤ |5 + 12 * (m : ℝ)| := by
        exact_mod_cast (show 7 ≤ |5 + 12 * m| by simp only [abs_eq_max_neg]; omega)
      exact (sub_le_self _ (div_nonneg (le_max_left _ _) hden.le)).trans
        (far_shift ht ht' hv h n).le

/-- A short plane cannot attain the lower gap 714.  Here d and S are
the squared lengths in the marked basis, the pairing is 12 b, and
R is the ratio.  The assumptions include centering, the directional
upper bound, positivity of the integral defect 10 b - d, and the
single competing shift with second coordinate of absolute value 12. -/
theorem plane_gap {d S b p R : ℝ} (hd : 145 ≤ d) (hS : 0 < S) (hp : 4096 ≤ p)
    (hdet : S * d = 24 * (p + 6 * b ^ 2)) (hcent : 24 * b ≤ S)
    (hdir : 23 * (R * S) ≤ 24 * (25 * p + 726))
    (hj : 1 ≤ 10 * b - d) (hshift : 144 * (10 * b - d) ≤ (25 - R) * S) :
    714 < (25 - R) * (p + 864) := by
  by_contra! h
  have hp' : 0 < p + 864 := by linarith
  have hd' : 0 < d := by linarith
  have hR : 24 < R := by
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_right hh hp'.le]
  have hupper : 23 * S < 25 * p + 726 := by
    linarith only [hdir, mul_lt_mul_of_pos_right hR hS]
  have hj' : 10 * b - d < 6 := by
    by_contra! hh
    have h0 : 864 ≤ (25 - R) * S := by linarith
    linarith only [hupper, hp, mul_le_mul_of_nonneg_right h0 hp'.le,
      mul_le_mul_of_nonneg_right h hS.le]
  have hb : 14 ≤ b := by linarith
  have hgoal : 119 * (p + 6 * b ^ 2) < d * (p + 864) := by
    rcases le_total b 21 with hsmall | hlarge
    · have h₁ := mul_nonneg (show 0 ≤ d - 119 by linarith) (sub_nonneg.mpr hp)
      have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hsmall)
      linarith only [h₁, h₂, hb, hj']
    · have h₁ := mul_nonneg (show 0 ≤ d - 119 by linarith)
        (show 0 ≤ p + 6 * b ^ 2 - b * d by
          linarith only [hdet, mul_le_mul_of_nonneg_right hcent hd'.le])
      have h₂ : 0 < b * (d - 6 * b - 119) + 864 := by
        linarith only [mul_nonneg (show 0 ≤ b by linarith)
          (show 0 ≤ d - 10 * b + 6 by linarith), sq_nonneg (b - 21), hlarge]
      linarith only [h₁, mul_pos hd' h₂]
  have hlow := mul_le_mul_of_nonneg_right
    (show 144 ≤ (25 - R) * S by linarith) hp'.le
  have he := congrArg (fun x => x * (25 - R) * (p + 864)) hdet
  linarith only [he, hgoal, mul_le_mul_of_nonneg_right hlow hd'.le,
    mul_le_mul_of_nonneg_right h (show 0 ≤ p + 6 * b ^ 2 by nlinarith [sq_nonneg b])]

/-- For the six single-axis rows, suppose the shorter label t is
centered, 5t passes the midpoint and L is no farther from zero than
the translate 5t - d.  The sharp bound is stated after clearing the
positive denominator p + 6t². -/
theorem axis_gap {p d t L : ℤ} (hp : 0 < p)
    (hd : d = 23 ∨ d = 47 ∨ d = 71 ∨ d = 95 ∨ d = 119 ∨ d = 143)
    (ht : 2 * t ≤ d) (hpass : d < 10 * t) (hL : 0 ≤ L)
    (hnear : L ^ 2 ≤ (5 * t - d) ^ 2) :
    714 * (p + 6 * t ^ 2) ≤ 6 * (25 * t ^ 2 - L ^ 2) * (p + 864) ∧
      (714 * (p + 6 * t ^ 2) = 6 * (25 * t ^ 2 - L ^ 2) * (p + 864) ↔
        d = 119 ∧ t = 12 ∧ L = 59) := by
  let s := d / 10 + 1
  have hs : 119 ≤ d * (10 * s - d) ∧
      119 * s ^ 2 ≤ 144 * (d * (10 * s - d)) ∧
      (d * (10 * s - d) = 119 → d = 119 ∧ s = 12) := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [s]
  have hst : s ≤ t := by unfold s; omega
  have hd0 : 0 < d := by omega
  have hdt := mul_nonneg hd0.le (sub_nonneg.mpr hst)
  have hbase : d * (10 * t - d) ≤ 25 * t ^ 2 - L ^ 2 := by linarith only [hnear]
  have h1 : 119 ≤ 25 * t ^ 2 - L ^ 2 := by linarith only [hs.1, hdt, hbase]
  have h2 : 119 * t ^ 2 ≤ 144 * (25 * t ^ 2 - L ^ 2) := by
    linarith only [hbase, hs.2.1, hdt,
      mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ d - (t + s) by omega)]
  constructor
  · linarith only [h2, mul_nonneg hp.le (sub_nonneg.mpr h1)]
  constructor
  · intro heq
    have hg : 25 * t ^ 2 - L ^ 2 = 119 := by
      by_contra hn
      have hpos := mul_pos hp (sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm hn)))
      linarith only [heq, h2, hpos]
    obtain ⟨hd', hs'⟩ := hs.2.2 (by linarith only [hs.1, hdt, hbase, hg])
    have ht' : t = 12 := by
      rw [hd'] at hbase
      linarith only [hbase, hg, hst, hs']
    rw [ht'] at hg
    exact ⟨hd', ht', by nlinarith [sq_nonneg (L - 59)]⟩
  · rintro ⟨_, rfl, rfl⟩
    ring

/-- The equality label forces the stated prime residue. -/
theorem equality_residue {p : ℤ} (h : 119 ∣ 12 ^ 2 + 20 * p) :
    p % 119 = 88 := by
  norm_num at h
  omega

open Real MeasureTheory

private theorem piece {a b c e : ℝ} (hab : a ≤ b) (hc : 0 < c) (he : e ≤ c * a)
    (hs : ∀ t ∈ Set.Ioo a b, saving t = c * t - e) :
    IntervalIntegrable (fun t => 1 / √(saving t)) volume a b ∧
      (∫ t in a..b, 1 / √(saving t)) = 2 * √(c*b-e) / c - 2 * √(c*a-e) / c := by
  have hcont : ContinuousOn (fun t => 2 * √(c * t - e) / c) (Set.Icc a b) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).sub
      continuous_const).sqrt |>.div_const _).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun x => 2 * √(c * x - e) / c) (1 / √(saving t)) t := by
    intro t ht
    have h0 : 0 < c * t - e := sub_pos.mpr (he.trans_lt (mul_lt_mul_of_pos_left ht.1 hc))
    have h := ((((hasDerivAt_id' t).const_mul c).sub_const e).sqrt h0.ne').const_mul 2
    rw [hs t ht]
    rw [show 1 / √(c * t - e) = 2 * (c * 1 / (2 * √(c * t - e))) / c by field_simp]
    exact h.div_const c
  have hint : IntervalIntegrable (fun t => 1 / √(saving t)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv (fun _ _ => by positivity)
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint⟩

/-- Integral in the coefficient of the square-root edge law.  This includes
the singularity at 6/5 and the change of nearest shift at 18/5. -/
private theorem pieces :
    IntervalIntegrable (fun t => 1 / √(saving t)) volume (6/5) 6 ∧
    (∫ t in (6/5 : ℝ)..6, 1 / √(saving t)) / (4 * π) =
      (√2 + √6) / (40 * π) := by
  have h₁ := piece (a := 6/5) (b := 18/5) (c := 120) (e := 144)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro t ht
      rcases ht with ⟨hl, hr⟩
      unfold saving
      rw [max_eq_left (by linarith : 240*t-576 ≤ 120*t-144), max_eq_right (by linarith)])
  have h₂ := piece (a := 18/5) (b := 6) (c := 240) (e := 576)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro t ht
      rcases ht with ⟨hl, _⟩
      unfold saving
      rw [max_eq_right (by linarith : 120*t-144 ≤ 240*t-576), max_eq_right (by linarith)])
  have ha : √288 = 12 * √2 := by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by positivity), mul_pow, sq_sqrt (by norm_num)]
    norm_num
  have hb : √864 = 12 * √6 := by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by positivity), mul_pow, sq_sqrt (by norm_num)]
    norm_num
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2, h₂.2]
  norm_num [ha, hb]
  ring

/-- The unnormalized integral has an integrable square-root singularity. -/
theorem edge_integrable :
    IntervalIntegrable (fun t => 1 / √(saving t)) volume (6/5) 6 :=
  pieces.1

/-- The two symmetric strips, divided by the full marked area 8π. -/
theorem edge_coefficient :
    (∫ t in (6/5 : ℝ)..6, 1 / √(saving t)) / (4 * π) =
      (√2 + √6) / (40 * π) :=
  pieces.2

open Filter
open scoped Topology

private theorem pos_saving {t : ℝ} (ht : 6/5 < t) : 0 < saving t := by
  have h1 : 120 * t - 144 ≤ saving t := (le_max_left _ _).trans (le_max_right _ _)
  linarith

/-- The normalized cusp slice is the inverse square root of this quantity.
The cutoff height is V and ε is the width immediately below 25. -/
def radicand (V ε t : ℝ) : ℝ := max (ε * V ^ 2) (saving t - ε * t ^ 2)

/-- Exact conversion of the strict inequalities to a height threshold. -/
theorem cusp_slice {t v V ε : ℝ} (hV : 7 ≤ V) (hv : 0 < v) (hε : 0 < ε) :
    (V < v ∧ 0 < saving t / (t ^ 2 + v ^ 2) ∧ saving t / (t ^ 2 + v ^ 2) < ε) ↔
      6/5 < t ∧ radicand V ε t < ε * v ^ 2 := by
  have h0 : (0 : ℝ) < t ^ 2 + v ^ 2 := by positivity
  have hs : 0 < saving t ↔ 6/5 < t := by
    refine ⟨?_, pos_saving⟩
    intro h
    unfold saving at h
    rcases lt_max_iff.mp h with h | h
    · linarith
    rcases lt_max_iff.mp h with h | h <;> linarith
  rw [lt_div_iff₀ h0, zero_mul, hs, div_lt_iff₀ h0, radicand, max_lt_iff,
    mul_lt_mul_iff_right₀ hε]
  rw [sq_lt_sq₀ (by linarith : 0 ≤ V) hv.le]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₂, h₁, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₂, h₁, by linarith⟩

private theorem normalized_continuous {V ε : ℝ} (hV : 7 ≤ V) (hε : 0 < ε) :
    Continuous (fun t => 1 / √(radicand V ε t)) := by
  have hs : Continuous saving :=
    continuous_const.max (((continuous_const.mul continuous_id).sub continuous_const).max
      ((continuous_const.mul continuous_id).sub continuous_const))
  have hr : Continuous (radicand V ε) :=
    continuous_const.max (hs.sub (continuous_const.mul (continuous_id.pow 2)))
  refine continuous_const.div hr.sqrt (fun t => ?_)
  apply (Real.sqrt_pos.mpr _).ne'
  have h0 : 0 < V := by linarith
  exact lt_of_lt_of_le (by positivity : 0 < ε * V ^ 2) (le_max_left _ _)

/-- The cusp contribution divided by √ε converges to the edge coefficient,
for any fixed starting height V ≥ 7. -/
theorem cusp_limit {V : ℝ} (hV : 7 ≤ V) :
    Tendsto (fun ε : ℝ =>
      (∫ t in (6/5 : ℝ)..6, 1 / √(radicand V ε t)) / (4 * π))
      (𝓝[>] 0) (𝓝 ((√2 + √6) / (40 * π))) := by
  rw [← edge_coefficient]
  apply Tendsto.div_const
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => 2 * (1 / √(saving t)))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    exact (normalized_continuous hV hε).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    refine ae_of_all _ ?_
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (6/5 : ℝ) ≤ 6)] at ht
    have hs := pos_saving ht.1
    have ht2 : t ^ 2 ≤ V ^ 2 := by nlinarith [ht.1, ht.2]
    have h1 : ε * V ^ 2 ≤ radicand V ε t := le_max_left _ _
    have h2 : saving t - ε * t ^ 2 ≤ radicand V ε t := le_max_right _ _
    have hr : 0 < radicand V ε t := by
      have h0 : 0 < V := by linarith
      exact lt_of_lt_of_le (by positivity) h1
    have h3 : √(saving t) ≤ 2 * √(radicand V ε t) := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      rw [mul_pow, Real.sq_sqrt hr.le]
      linarith only [h1,h2,hr,mul_le_mul_of_nonneg_left ht2 hε.le]
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · exact edge_integrable.const_mul 2
  · refine ae_of_all _ ?_
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (6/5 : ℝ) ≤ 6)] at ht
    have hs := pos_saving ht.1
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hu : Tendsto (fun ε : ℝ => radicand V ε t) (𝓝[>] 0) (𝓝 (saving t)) := by
      simpa [radicand,max_eq_right hs.le] using
        (h0.mul_const (V ^ 2)).max ((tendsto_const_nhds (x := saving t)).sub (h0.mul_const (t ^ 2)))
    exact tendsto_const_nhds.div hu.sqrt (Real.sqrt_pos.mpr hs).ne'

/-- The second class is strictly longer throughout this strip. -/
theorem longer {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 6) (hv : 7 ≤ v) (m n : ℤ) :
    1 < shift 5 t v m n := by
  have hm : 5 ≤ |5 + 12 * (m : ℝ)| := by
    exact_mod_cast (show 5 ≤ |5 + 12 * m| by simp only [abs_eq_max_neg]; omega)
  have hsq : 25 ≤ (5 + 12 * (m : ℝ)) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hm]
  have ht2 : t ^ 2 ≤ 36 := by nlinarith
  have hv2 : 49 ≤ v ^ 2 := by nlinarith
  have hden : 0 < t ^ 2 + v ^ 2 := by linarith [sq_nonneg t]
  rw [shift, lt_div_iff₀ hden, mul_pow (5 + 12 * (m : ℝ))]
  linarith only [ht2, hv2, mul_le_mul_of_nonneg_right hsq (sq_nonneg v),
    sq_nonneg ((5 + 12 * (m : ℝ)) * t - 12 * (n : ℝ))]

/-- Heights at which the actual minimum lies strictly within ε
below 25. The value 25 itself is excluded. -/
def heights (V ε t : ℝ) : Set ℝ :=
  {v | V < v ∧ ∃ R, IsLeast {r | ∃ m n : ℤ, shift 5 t v m n = r} R ∧
    25 - ε < R ∧ R < 25}

private theorem heights_iff {V ε t v : ℝ} (hV : 7 ≤ V) (hε : 0 < ε)
    (ht : 0 ≤ t) (ht' : t ≤ 6) :
    v ∈ heights V ε t ↔ 6/5 < t ∧ v ∈ Set.Ioi (√(radicand V ε t / ε)) := by
  have h0 : 0 < V := by linarith
  have hr : 0 < radicand V ε t := lt_of_lt_of_le
    (by positivity : 0 < ε * V ^ 2) (le_max_left _ _)
  by_cases hv : 0 < v
  · rw [Set.mem_Ioi, Real.sqrt_lt (by positivity) hv.le, div_lt_iff₀ hε, mul_comm (v ^ 2),
      ← cusp_slice hV hv hε]
    constructor
    · rintro ⟨h₁, R, hR, h₂, h₃⟩
      have he := hR.unique (minimum ht ht' (by linarith))
      exact ⟨h₁, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, _, minimum ht ht' (hV.trans h₁.le), by linarith, by linarith⟩
  · constructor
    · exact fun h => (hv (h0.trans h.1)).elim
    · exact fun h => (hv ((Real.sqrt_nonneg _).trans_lt h.2)).elim

/-- Actual hyperbolic length of a vertical slice. -/
noncomputable def slice (V ε t : ℝ) : ℝ := ∫ v in heights V ε t, 1 / v ^ 2

theorem slice_eq {V ε t : ℝ} (hV : 7 ≤ V) (hε : 0 < ε)
    (ht : 6/5 < t) (ht' : t ≤ 6) :
    slice V ε t = 1 / √(radicand V ε t) * √ε := by
  have hs : heights V ε t = Set.Ioi (√(radicand V ε t / ε)) := by
    ext v
    exact (heights_iff hV hε (by linarith) ht').trans (and_iff_right ht)
  have h0 : 0 < V := by linarith
  have hr : 0 < radicand V ε t := lt_of_lt_of_le
    (by positivity : 0 < ε * V ^ 2) (le_max_left _ _)
  have hc : 0 < √(radicand V ε t / ε) := by positivity
  have hi := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc
  norm_num [Real.rpow_neg_one] at hi
  rw [slice, hs]
  simp only [one_div]
  rw [hi, Real.sqrt_div hr.le, inv_div, div_eq_mul_inv, mul_comm]

/-- Normalized hyperbolic area of the two symmetric parts above height V.
The marking is shortest by `marking_iff`, so this is exactly the strict
ratio event on the cusp.  The diagram outside this cusp is not needed here. -/
theorem cusp_area_limit {V : ℝ} (hV : 7 ≤ V) :
    Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..6, slice V ε t) / (4 * π * √ε))
      (𝓝[>] 0) (𝓝 ((√2 + √6) / (40 * π))) := by
  apply (cusp_limit hV).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have h₁ : Set.EqOn (slice V ε) (fun _ => (0 : ℝ)) (Set.uIoc (0 : ℝ) (6/5)) := by
    rw [Set.uIoc_of_le (by norm_num)]
    intro t ht
    have hs : heights V ε t = ∅ := by
      ext v
      simp only [heights_iff hV hε ht.1.le (by linarith [ht.2]),
        not_lt.mpr ht.2, false_and, Set.notMem_empty]
    simp [slice, hs]
  have h₂ : Set.EqOn (slice V ε) (fun t => 1 / √(radicand V ε t) * √ε)
      (Set.uIoc (6/5 : ℝ) 6) := by
    rw [Set.uIoc_of_le (by norm_num)]
    intro t ht
    exact slice_eq hV hε ht.1 ht.2
  have hleft : IntervalIntegrable (slice V ε) volume 0 (6/5) :=
    IntervalIntegrable.congr h₁.symm intervalIntegrable_const
  have hright : IntervalIntegrable (slice V ε) volume (6/5) 6 :=
    IntervalIntegrable.congr h₂.symm ((normalized_continuous hV hε).mul
      continuous_const |>.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
    intervalIntegral.integral_congr_ae (ae_of_all _ (fun _ ht => h₁ ht)),
    intervalIntegral.integral_congr_ae (ae_of_all _ (fun _ ht => h₂ ht)),
    intervalIntegral.integral_mul_const]
  simp only [intervalIntegral.integral_zero, zero_add]
  field_simp

end GrossCrossings.Directional.EdgeCusp
