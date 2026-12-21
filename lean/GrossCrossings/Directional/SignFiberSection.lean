import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Geometric integrals for signs on one horizontal circle

The vertical height is normalized to the interval from -1 to 1. For a
horizontal section of width h the visible fraction is min(1, h / z), where
z is the shortest length divided by the disk radius. These identities
compute the geometric integral only. They require no probability model.
-/

namespace GrossCrossings.Directional.SignFiberSection

open MeasureTheory Real Set
open scoped Real Interval

/-- Integration over all normalized shortest lengths at a fixed width. -/
theorem integral_section {r : ℕ} (hr : 3 < r) {h : ℝ} (hh : 0 ≤ h) :
    (∫ z : ℝ in Ioi 0, z ^ 2 * min 1 (h / z) ^ r) =
      h ^ 3 * (r : ℝ) / (3 * ((r : ℝ) - 3)) := by
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  rcases hh.eq_or_lt with he | hp
  · subst h
    simp [zero_pow (show r ≠ 0 by omega)]
  let f : ℝ → ℝ := fun z => z ^ 2 * min 1 (h / z) ^ r
  have ha : (2 : ℝ) - r < -1 := by linarith
  have e₁ : EqOn f (fun z => z ^ 2) (Ioc 0 h) := by
    intro z hz
    simp only [f, min_eq_left ((one_le_div hz.1).2 hz.2), one_pow, mul_one]
  have e₂ : EqOn f (fun z => h ^ r * z ^ ((2 : ℝ) - r)) (Ioi h) := by
    intro z hz
    have hz' : 0 < z := lt_trans hp hz
    simp only [f, min_eq_right ((div_le_one hz').2 (le_of_lt hz)), div_pow,
      Real.rpow_sub hz', Real.rpow_two, Real.rpow_natCast]
    ring
  have a₁ : IntegrableOn f (Ioc 0 h) :=
    ((show Continuous (fun z : ℝ => z ^ 2) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun e₁.symm measurableSet_Ioc
  have a₂ : IntegrableOn f (Ioi h) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt ha hp).const_mul (h ^ r))
      e₂.symm measurableSet_Ioi
  have hd : Disjoint (Ioc (0 : ℝ) h) (Ioi h) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  change (∫ z in Ioi (0 : ℝ), f z) = _
  rw [← Ioc_union_Ioi_eq_Ioi hp.le, setIntegral_union hd measurableSet_Ioi a₁ a₂,
    setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioi e₂,
    ← intervalIntegral.integral_of_le hp.le, integral_pow, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt ha hp, show (2 : ℝ) - r + 1 = 3 - r by ring,
    Real.rpow_sub hp, Real.rpow_natCast, show h ^ (3 : ℝ) = h ^ (3 : ℕ) by norm_cast]
  have h₁ : (r : ℝ) - 3 ≠ 0 := by linarith
  have h₂ : 3 - (r : ℝ) ≠ 0 := by linarith
  norm_num
  field_simp
  ring

/-- The integral of the cubed chord length of the unit disk. -/
theorem integral_width_cube :
    (∫ y in (-1 : ℝ)..1, (2 * √(1 - y ^ 2)) ^ 3) = 3 * π := by
  calc
    _ = ∫ y in sin (-(π / 2))..sin (π / 2), (2 * √(1 - y ^ 2)) ^ 3 := by
      rw [sin_neg, sin_pi_div_two]
    _ = ∫ x in (-(π / 2))..(π / 2), (2 * √(1 - sin x ^ 2)) ^ 3 * cos x :=
      (intervalIntegral.integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x)
        continuousOn_cos (by fun_prop)).symm
    _ = ∫ x in (-(π / 2))..(π / 2), 8 * cos x ^ (2 + 2) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (neg_le_self (half_pos Real.pi_pos).le), Set.mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq hx.1.le hx.2]
      ring
    _ = 3 * π := by
      rw [intervalIntegral.integral_const_mul, integral_cos_pow, integral_cos_sq]
      norm_num
      ring

/-- The iterated section integral before multiplying by the Haar density factor. -/
theorem integral_disk {r : ℕ} (hr : 3 < r) :
    (∫ y in (-1 : ℝ)..1, ∫ z : ℝ in Ioi 0,
        z ^ 2 * min 1 (2 * √(1 - y ^ 2) / z) ^ r) =
      π * (r : ℝ) / ((r : ℝ) - 3) := by
  have e : ∀ y : ℝ, (∫ z : ℝ in Ioi 0,
      z ^ 2 * min 1 (2 * √(1 - y ^ 2) / z) ^ r) =
      ((r : ℝ) / (3 * ((r : ℝ) - 3))) * (2 * √(1 - y ^ 2)) ^ 3 := by
    intro y
    rw [integral_section hr (show 0 ≤ 2 * √(1 - y ^ 2) by positivity)]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_width_cube]
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hn : (r : ℝ) - 3 ≠ 0 := by linarith
  field_simp

/-- The normalized geometric factor in the common-fiber contribution. -/
theorem normalized_integral {r : ℕ} (hr : 3 < r) :
    6 / π ^ 3 * (∫ y in (-1 : ℝ)..1, ∫ z : ℝ in Ioi 0,
        z ^ 2 * min 1 (2 * √(1 - y ^ 2) / z) ^ r) =
      6 * (r : ℝ) / (π ^ 2 * ((r : ℝ) - 3)) := by
  rw [integral_disk hr]
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hn : (r : ℝ) - 3 ≠ 0 := by linarith
  field_simp

end GrossCrossings.Directional.SignFiberSection
