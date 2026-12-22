import GrossCrossings.Directional.SignFiberCDF

/-!
# A finite-order representation by a random dilation

For any continuous weight, slicing the disk in either direction gives
the same weighted integral. With the weight 1 - (z/a)^(r-3), this
identifies the normalized clipped section with the CDF of the product
of a length drawn from the limiting density and an independent Pareto
factor with exponent r-3.
-/

namespace GrossCrossings.Directional.SignFiberPareto

open MeasureTheory Set Real SignFiberClipped SignFiberProfile
open scoped Real Interval

private noncomputable def slice (g : ℝ → ℝ) (y z : ℝ) : ℝ :=
  (Iic (width y)).indicator (fun t : ℝ => t ^ 2 * g t) z

private theorem slice_integrable {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Integrable (Function.uncurry (slice g))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioc 0 a))) := by
  let S := {p : ℝ × ℝ | p.2 ≤ width p.1}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_snd (show Continuous fun p : ℝ × ℝ => width p.1 by
      unfold width
      fun_prop)).measurableSet
  have he : Function.uncurry (slice g) =
      S.indicator (fun p : ℝ × ℝ => p.2 ^ 2 * g p.2) := by
    funext p
    by_cases h : p.2 ≤ width p.1
    · rw [indicator_of_mem (show p ∈ S from h)]
      exact indicator_of_mem (show p.2 ∈ Iic (width p.1) from h) (fun t : ℝ => t ^ 2 * g t)
    · rw [indicator_of_notMem (show p ∉ S from h)]
      exact indicator_of_notMem (show p.2 ∉ Iic (width p.1) from h) (fun t : ℝ => t ^ 2 * g t)
  have h : IntegrableOn (fun p : ℝ × ℝ => p.2 ^ 2 * g p.2) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a)
      (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (by fun_prop)
  rw [he, Measure.prod_restrict]
  exact Integrable.indicator (h.mono_set (prod_mono_right Ioc_subset_Icc_self)) hS

private theorem slice_z (g : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    (∫ z in Ioc (0 : ℝ) (min a 2), slice g y z) =
      ∫ z in (0 : ℝ)..min a (width y), z ^ 2 * g z := by
  have h₀ : 0 ≤ width y := by unfold width; positivity
  have h₂ : width y ≤ 2 := by
    unfold width
    have hs : √(1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg y])
    linarith
  unfold slice
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_assoc,
    min_eq_right h₂, intervalIntegral.integral_of_le (le_min ha h₀)]

private theorem slice_y (g : ℝ → ℝ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2) :
    1 / π * (∫ y in Icc (-1 : ℝ) 1, slice g y z) = density z * g z := by
  let v := √(1 - z ^ 2 / 4)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : v ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg z])
  have hs : 0 ≤ 1 - z ^ 2 / 4 := by nlinarith
  have he (y : ℝ) : z ≤ width y ↔ y ∈ Icc (-v) v := by
    unfold width
    rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2),
      Real.le_sqrt' (by positivity : 0 < z / 2), Set.mem_Icc, ← abs_le]
    unfold v
    rw [Real.le_sqrt (abs_nonneg _) hs, sq_abs]
    constructor <;> intro h <;> linarith
  have hid : (fun y => slice g y z) = (Icc (-v) v).indicator (fun _ => z ^ 2 * g z) := by
    funext y
    by_cases h : z ≤ width y
    · rw [indicator_of_mem ((he y).mp h)]
      exact indicator_of_mem (show z ∈ Iic (width y) from h) _
    · rw [indicator_of_notMem (mt (he y).mpr h)]
      exact indicator_of_notMem (show z ∉ Iic (width y) from h) _
  rw [hid, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right
    (Icc_subset_Icc (neg_le_neg hv1) hv1), setIntegral_const, volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ v - -v), smul_eq_mul]
  unfold v density
  ring

/-- The section formula for any continuous weight in the length coordinate. -/
theorem weighted_disk {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : Continuous g) :
    1 / π * (∫ y in (-1 : ℝ)..1, ∫ z in (0 : ℝ)..min a (width y), z ^ 2 * g z) =
      ∫ z in (0 : ℝ)..min a 2, density z * g z := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (le_min ha (by norm_num : (0 : ℝ) ≤ 2))]
  simp only [← slice_z g ha]
  rw [integral_integral_swap (f := slice g) (slice_integrable hg _),
    ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hz =>
    slice_y g hz.1 (hz.2.trans (min_le_right _ _))

/-- The antiderivative at each fixed chord is the normalized clipped mass. -/
theorem weighted_chord {r : ℕ} (hr : 3 < r) {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    ((r : ℝ) - 3) / r * clippedSection r a h =
      ∫ z in (0 : ℝ)..min a h, z ^ 2 * (1 - (z / a) ^ (r - 3)) := by
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  have hp : 0 < (r : ℝ) := by linarith
  have eq (z : ℝ) : z ^ 2 * (1 - (z / a) ^ (r - 3)) =
      z ^ 2 - z ^ (r - 1) / a ^ (r - 3) := by
    rw [mul_sub, mul_one, div_pow, ← mul_div_assoc, ← pow_add,
      show 2 + (r - 3) = r - 1 by omega]
  have it : IntervalIntegrable (fun z : ℝ => z ^ (r - 1) / a ^ (r - 3))
      volume 0 (min a h) :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have ip : (∫ z in (0 : ℝ)..min a h, z ^ (r - 1)) = min a h ^ r / (r : ℝ) := by
    rw [integral_pow, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r),
      zero_pow (by omega : r ≠ 0), sub_zero]
  simp only [eq]
  have hc : Continuous (fun z : ℝ => z ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) it,
    intervalIntegral.integral_div, ip, integral_pow]
  have ap : a ^ r = a ^ (r - 3) * a ^ 3 := by
    rw [← pow_add, Nat.sub_add_cancel hr.le]
  rw [sub_eq_iff_eq_add.mp (section_error hr ha.le hh), ap]
  norm_num
  field_simp
  ring

/-- Exact Pareto mixture for the finite-order geometric CDF. -/
theorem K_pareto {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 0 < a) :
    ((r : ℝ) - 3) / r * K r a =
      ∫ z in (0 : ℝ)..min a 2, density z * (1 - (z / a) ^ (r - 3)) := by
  rw [← weighted_disk ha.le (g := fun z => 1 - (z / a) ^ (r - 3)) (by fun_prop)]
  unfold K
  rw [mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ =>
    weighted_chord hr ha (show 0 ≤ width y by unfold width; positivity)

end GrossCrossings.Directional.SignFiberPareto
