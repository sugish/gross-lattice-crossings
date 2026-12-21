import GrossCrossings.Directional.SignFiberClipped
import GrossCrossings.Directional.SignFiberProfile
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The chord integral and the distribution of shortest lengths

A completely covered circle at height y has normalized length z ≤ width y.
Integrating first in y gives the cumulative density in the length coordinate.
-/

namespace GrossCrossings.Directional.SignFiberCDF

open MeasureTheory Real Set SignFiberClipped SignFiberProfile
open scoped Real Interval

private noncomputable def kernel (y z : ℝ) : ℝ :=
  (Iic (width y)).indicator (fun t : ℝ => t ^ 2) z

private theorem integral_z {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    (∫ z in Ioc (0 : ℝ) a, kernel y z) = min a (width y) ^ 3 / 3 := by
  have hh : 0 ≤ width y := by unfold width; positivity
  unfold kernel
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    ← intervalIntegral.integral_of_le (le_min ha hh), integral_pow]
  norm_num

private theorem integral_y {z : ℝ} (hz : 0 < z) :
    (∫ y in Icc (-1 : ℝ) 1, kernel y z) = 2 * z ^ 2 * √(1 - z ^ 2 / 4) := by
  by_cases h : z ≤ 2
  · let v := √(1 - z ^ 2 / 4)
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hv1 : v ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg z])
    have hs : 0 ≤ 1 - z ^ 2 / 4 := by nlinarith
    have he (y : ℝ) : z ≤ width y ↔ y ∈ Icc (-v) v := by
      unfold width
      rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2),
        Real.le_sqrt' (by positivity : 0 < z / 2), Set.mem_Icc, ← abs_le]
      unfold v
      rw [Real.le_sqrt (abs_nonneg _) hs, sq_abs]
      constructor <;> intro h' <;> linarith
    have hid : (fun y => kernel y z) = (Icc (-v) v).indicator (fun _ => z ^ 2) := by
      funext y
      by_cases h' : z ≤ width y
      · rw [indicator_of_mem ((he y).mp h')]
        exact indicator_of_mem (show z ∈ Iic (width y) from h') _
      · rw [indicator_of_notMem (mt (he y).mpr h')]
        exact indicator_of_notMem (show z ∉ Iic (width y) from h') _
    rw [hid, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right
      (Icc_subset_Icc (neg_le_neg hv1) hv1), setIntegral_const, volume_real_Icc,
      max_eq_left (by linarith : 0 ≤ v - -v), smul_eq_mul]
    unfold v
    ring
  · have he : (fun y => kernel y z) = fun _ => (0 : ℝ) := by
      funext y
      have hw : width y ≤ 2 := by
        unfold width
        have h₁ : √(1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg y])
        linarith
      exact indicator_of_notMem (show z ∉ Iic (width y) from fun hp => h (le_trans hp hw)) _
    rw [he, Real.sqrt_eq_zero_of_nonpos (by nlinarith : 1 - z ^ 2 / 4 ≤ 0)]
    simp

private theorem kernel_integrable (a : ℝ) :
    Integrable (Function.uncurry kernel)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioc 0 a))) := by
  let S := {p : ℝ × ℝ | p.2 ≤ width p.1}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_snd (show Continuous fun p : ℝ × ℝ => width p.1 by
      unfold width
      fun_prop)).measurableSet
  have he : Function.uncurry kernel = S.indicator (fun p : ℝ × ℝ => p.2 ^ 2) := by
    funext p
    by_cases h : p.2 ≤ width p.1
    · rw [indicator_of_mem (show p ∈ S from h)]
      exact indicator_of_mem (show p.2 ∈ Iic (width p.1) from h) _
    · rw [indicator_of_notMem (show p ∉ S from h)]
      exact indicator_of_notMem (show p.2 ∉ Iic (width p.1) from h) _
  have hk : IntegrableOn (fun p : ℝ × ℝ => p.2 ^ 2) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a)
      (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (by fun_prop)
  rw [he, Measure.prod_restrict]
  exact Integrable.indicator (hk.mono_set (prod_mono_right Ioc_subset_Icc_self)) hS

/-- The geometric expression for the completely covered circles has the
density from the length profile, including at and beyond the right endpoint. -/
theorem F_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    F a = ∫ z in (0 : ℝ)..a, density z := by
  unfold F
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha]
  simp only [← integral_z ha]
  rw [integral_integral_swap (f := kernel) (kernel_integrable a),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro z hz
  dsimp only
  rw [integral_y hz.1]
  unfold density
  ring

/-- Closed form for the cumulative mass on its support. -/
theorem F_cdf {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    F a = 2 / π * (arcsin (a / 2) - a / 2 * (1 - a ^ 2 / 2) * √(1 - a ^ 2 / 4)) := by
  rw [F_eq_integral ha, cdf ha ha']

/-- The integrated density is also a uniform approximation at finite order. -/
theorem K_bounds {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ K r a - (∫ z in (0 : ℝ)..a, density z) ∧
      K r a - (∫ z in (0 : ℝ)..a, density z) ≤ 3 / ((r : ℝ) - 3) := by
  rw [← F_eq_integral ha]
  exact clipped_bounds hr ha

/-- Uniform convergence in the nonnegative cutoff for the section model. -/
theorem K_tendstoUniformlyOn :
    TendstoUniformlyOn K (fun a => ∫ z in (0 : ℝ)..a, density z) Filter.atTop (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Filter.eventually_gt_atTop (3 + 3 / ε)), Filter.eventually_gt_atTop (3 : ℕ)]
    with r hr hr' a ha
  have h₁ : 3 / ε < (r : ℝ) - 3 := by linarith
  have h₂ : 0 < (r : ℝ) - 3 := lt_trans (by positivity) h₁
  obtain ⟨hlo, hhi⟩ := K_bounds hr' (show 0 ≤ a from ha)
  rw [dist_comm, Real.dist_eq, abs_of_nonneg hlo]
  exact lt_of_le_of_lt hhi ((div_lt_iff₀ h₂).mpr
    (by linarith [(div_lt_iff₀ hε).mp h₁]))

end GrossCrossings.Directional.SignFiberCDF
