import GrossCrossings.Directional.SignFiberSection
import Mathlib.Tactic.GCongr

/-!
# Cumulative mass of one horizontal circle at finite moment order

Integrate only through a prescribed normalized shortest length a. At fixed
width the cutoff replaces that width by its minimum with a. Subtract the
remaining tail from the full integral for this smaller width.
-/

namespace GrossCrossings.Directional.SignFiberClipped

open MeasureTheory Real Set SignFiberSection
open scoped Real Interval

/-- The positive-length integral with the cutoff z ≤ a. -/
noncomputable def clippedSection (r : ℕ) (a h : ℝ) : ℝ :=
  ∫ z : ℝ in Ioi 0, (Iic a).indicator (fun t : ℝ => t ^ 2 * min 1 (h / t) ^ r) z

/-- Exact error above the contribution of completely covered circles. -/
theorem section_error {r : ℕ} (hr : 3 < r) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    clippedSection r a h - min a h ^ 3 / 3 =
      (min a h ^ 3 - min a h ^ r * (a ^ 3 / a ^ r)) / ((r : ℝ) - 3) := by
  unfold clippedSection
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rcases ha.eq_or_lt with h0 | ha'
  · subst a
    simp [min_eq_left hh]
  rcases hh.eq_or_lt with h0 | hh'
  · subst h
    simp [min_eq_right ha, zero_pow (show r ≠ 0 by omega)]
  let b := min a h
  have hb : 0 < b := lt_min ha' hh'
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  let f : ℝ → ℝ := fun z => z ^ 2 * min 1 (b / z) ^ r
  have e₁ : EqOn (fun z : ℝ => z ^ 2 * min 1 (h / z) ^ r) f (Ioc 0 a) := by
    intro z hz
    have hza : 1 ≤ a / z := (one_le_div hz.1).mpr hz.2
    dsimp only [f, b]
    rw [← min_div_div_right hz.1.le, ← min_assoc, min_eq_left hza]
  have e₂ : EqOn f (fun z => b ^ r * z ^ ((2 : ℝ) - r)) (Ioi a) := by
    intro z hz
    have hz' : 0 < z := lt_trans ha' hz
    have hbz : b ≤ z := (min_le_left a h).trans (le_of_lt hz)
    simp only [f, min_eq_right ((div_le_one hz').2 hbz), div_pow,
      Real.rpow_sub hz', Real.rpow_two, Real.rpow_natCast]
    ring
  have hfull : (∫ z in Ioi (0 : ℝ), f z) = b ^ 3 * (r : ℝ) / (3 * ((r : ℝ) - 3)) :=
    integral_section hr hb.le
  have hf : IntegrableOn f (Ioi 0) := by
    by_contra hno
    have hzero : (∫ z in Ioi (0 : ℝ), f z) = 0 := integral_undef hno
    rw [hfull] at hzero
    exact (ne_of_gt (by positivity)) hzero
  have h₁ : IntegrableOn f (Ioc 0 a) := hf.mono_set fun _ hz => hz.1
  have h₂ : IntegrableOn f (Ioi a) := hf.mono_set (Ioi_subset_Ioi ha)
  have hdis : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have he : (2 : ℝ) - r < -1 := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi ha, setIntegral_union hdis measurableSet_Ioi h₁ h₂,
    setIntegral_congr_fun measurableSet_Ioi e₂, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt he ha', show (2 : ℝ) - r + 1 = 3 - r by ring,
    Real.rpow_sub ha', Real.rpow_natCast, show a ^ (3 : ℝ) = a ^ (3 : ℕ) by norm_cast] at hfull
  rw [setIntegral_congr_fun measurableSet_Ioc e₁, eq_sub_of_add_eq hfull]
  have hne : 3 - (r : ℝ) ≠ 0 := by linarith
  dsimp only [b]
  field_simp
  ring

theorem section_bounds {r : ℕ} (hr : 3 < r) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    0 ≤ clippedSection r a h - min a h ^ 3 / 3 ∧
    clippedSection r a h - min a h ^ 3 / 3 ≤ h ^ 3 / ((r : ℝ) - 3) := by
  rw [section_error hr ha hh]
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  have hb : 0 ≤ min a h := le_min ha hh
  constructor
  · refine div_nonneg (sub_nonneg.mpr ?_) hd.le
    rcases ha.eq_or_lt with h0 | ha'
    · subst a
      simp [min_eq_left hh]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < a ^ r)]
    calc
      _ = min a h ^ 3 * min a h ^ (r - 3) * a ^ 3 := by
        rw [← pow_add, Nat.add_sub_of_le hr.le]
      _ ≤ min a h ^ 3 * a ^ (r - 3) * a ^ 3 := by gcongr; exact min_le_left _ _
      _ = min a h ^ 3 * a ^ r := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hr.le]
  · apply div_le_div_of_nonneg_right _ hd.le
    exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ hb (min_le_right _ _) _)

/-- Chord width at a fixed height of the unit disk. -/
noncomputable def width (y : ℝ) : ℝ := 2 * √(1 - y ^ 2)

/-- Cumulative contribution at finite order. -/
noncomputable def K (r : ℕ) (a : ℝ) : ℝ :=
  1 / π * ∫ y in (-1 : ℝ)..1, clippedSection r a (width y)

/-- Cumulative contribution from the completely covered circles. -/
noncomputable def F (a : ℝ) : ℝ :=
  1 / π * ∫ y in (-1 : ℝ)..1, min a (width y) ^ 3 / 3

private theorem width_nonneg (y : ℝ) : 0 ≤ width y := by
  unfold width
  positivity

private theorem continuous_clipped {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun y => clippedSection r a (width y)) := by
  have he (y : ℝ) : clippedSection r a (width y) =
      (min a (width y) ^ 3 - min a (width y) ^ r * (a ^ 3 / a ^ r)) /
        ((r : ℝ) - 3) + min a (width y) ^ 3 / 3 :=
    sub_eq_iff_eq_add.mp (section_error hr ha (width_nonneg y))
  simp only [he]
  unfold width
  fun_prop

/-- The error bound is uniform in the cutoff, including a = 0. -/
theorem clipped_bounds {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ K r a - F a ∧ K r a - F a ≤ 3 / ((r : ℝ) - 3) := by
  have hi := (continuous_clipped hr ha).intervalIntegrable
    (μ := volume) (-1 : ℝ) 1
  have hc : Continuous (fun y => min a (width y) ^ 3 / 3) := by
    unfold width
    fun_prop
  have hj := hc.intervalIntegrable (μ := volume) (-1 : ℝ) 1
  have hk : Continuous (fun y => width y ^ 3 / ((r : ℝ) - 3)) := by
    unfold width
    fun_prop
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  unfold K F
  rw [← mul_sub, ← intervalIntegral.integral_sub hi hj]
  constructor
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab
      (fun y _ => (section_bounds hr ha (width_nonneg y)).1))
  · have hu := intervalIntegral.integral_mono_on hab (hi.sub hj)
      (hk.intervalIntegrable (μ := volume) (-1 : ℝ) 1)
      (fun y _ => (section_bounds hr ha (width_nonneg y)).2)
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / π)).trans_eq ?_
    unfold width
    rw [intervalIntegral.integral_div, integral_width_cube]
    have hr' : (3 : ℝ) < r := by exact_mod_cast hr
    have hne : (r : ℝ) - 3 ≠ 0 := by linarith
    field_simp

theorem K_zero (r : ℕ) : K r 0 = 0 := by
  simp [K, clippedSection, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

theorem F_zero : F 0 = 0 := by
  simp [F, min_eq_left (width_nonneg _)]

theorem F_of_two_le {a : ℝ} (ha : 2 ≤ a) : F a = 1 := by
  have h (y : ℝ) : width y ≤ a := by
    unfold width
    have hs : √(1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg y])
    linarith
  unfold F
  simp only [min_eq_right (h _)]
  unfold width
  rw [intervalIntegral.integral_div, integral_width_cube]
  field_simp

end GrossCrossings.Directional.SignFiberClipped
