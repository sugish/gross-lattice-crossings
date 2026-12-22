import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.Modular

/-!
# Cusp density in standard modular coordinates

Use the closed modular domain and the hyperbolic area element dx dy / y².
We calculate its normalizing constant by vertical slices. In the part where
the height is at least one every horizontal slice has width one. The change
of variables s = 1 / √y then gives the shortest-length density 6s/π.
The identification of hyperbolic area with the invariant shape law is an
external input to this coordinate calculation.
-/

namespace GrossCrossings.Directional.SignFiberHaarDensity

open MeasureTheory Real Set Function
open scoped Interval UpperHalfPlane

noncomputable section

variable {x y b : ℝ}

/-- The horizontal slice in the coordinate plane. -/
def slice (y : ℝ) : Set ℝ := {x | 1 ≤ x ^ 2 + y ^ 2 ∧ |x| ≤ 1/2}

theorem mem_fd_iff (z : ℍ) : z ∈ ModularGroup.fd ↔ z.re ∈ slice z.im := by
  change (1 ≤ z.re * z.re + z.im * z.im ∧ |z.re| ≤ 1/2) ↔ _
  simp only [slice, mem_ofPred, sq]

theorem slice_above_one (hy : 1 ≤ y) : slice y = Icc (-(1/2)) (1/2) := by
  ext x
  have h : 1 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x]
  simp only [slice, mem_ofPred, h, true_and, mem_Icc, abs_le]

theorem slice_width (hy : 1 ≤ y) : volume.real (slice y) = 1 := by
  rw [slice_above_one hy, volume_real_Icc]
  norm_num

theorem length_mem (hy : 1 ≤ y) : 1 / √y ∈ Ioc (0 : ℝ) 1 := by
  have h : 1 ≤ √y := one_le_sqrt.mpr hy
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h),
    (div_le_one (zero_lt_one.trans_le h)).mpr h⟩

private theorem invert_height {s : ℝ} (hs : 0 < s) :
    1 / √(1 / s ^ 2) = s := by
  rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq hs.le, one_div_one_div]

private theorem invert_length (hy : 0 < y) :
    1 / (1 / √y) ^ 2 = y := by
  rw [div_pow, one_pow, sq_sqrt hy.le, one_div_one_div]

private theorem height_image (hb : 0 < b) :
    (fun s : ℝ ↦ 1 / s ^ 2) '' Ioc 0 b = Ici (1 / b ^ 2) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact one_div_le_one_div_of_le (pow_pos hs.1 2) (pow_le_pow_left₀ hs.1.le hs.2 2)
  · intro ht
    have ht' : 1 / b ^ 2 ≤ t := ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht'
    refine ⟨1 / √t, ⟨by positivity, ?_⟩, invert_length ht0⟩
    rw [← invert_height hb]
    exact one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt ht')

private theorem height_inj (b : ℝ) : InjOn (fun s : ℝ ↦ 1 / s ^ 2) (Ioc 0 b) := by
  intro s hs t ht he
  exact (invert_height hs.1).symm.trans
    ((congrArg (fun y ↦ 1 / √y) he).trans (invert_height ht.1))

private theorem deriv_height (b : ℝ) :
    ∀ s ∈ Ioc (0 : ℝ) b,
    HasDerivWithinAt (fun t : ℝ ↦ 1 / t ^ 2) (-(2 / s ^ 3)) (Ioc 0 b) s := by
  intro s hs
  have hs0 := hs.1
  apply HasDerivAt.hasDerivWithinAt
  have h := ((hasDerivAt_id' s).pow 2).inv (by change s ^ 2 ≠ 0; positivity)
  convert! h using 1
  · ext t
    simp [one_div]
  · norm_num
    field_simp

private theorem jacobian (g : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    |-(2 / s ^ 3)| • (g (1 / √(1 / s ^ 2)) / (1 / s ^ 2) ^ 2) = 2 * s * g s := by
  rw [abs_neg, abs_of_pos (by positivity), invert_height hs, smul_eq_mul]
  field_simp

/-- Integrability can be checked on the finite interval. -/
theorem integrable_height_iff (hb : 0 < b) (g : ℝ → ℝ) :
    IntegrableOn (fun y : ℝ ↦ g (1 / √y) / y ^ 2) (Ici (1 / b ^ 2)) ↔
      IntervalIntegrable (fun s : ℝ ↦ 2 * s * g s) volume 0 b := by
  rw [← height_image hb, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioc (deriv_height b) (height_inj b),
    intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  exact ⟨fun h ↦ h.congr_fun (fun _ hs ↦ jacobian g hs.1) measurableSet_Ioc,
    fun h ↦ h.congr_fun (fun _ hs ↦ (jacobian g hs.1).symm) measurableSet_Ioc⟩

/-- The analytic substitution works for every positive cutoff. -/
theorem height_integral (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ y : ℝ in Ioi (1 / b ^ 2), g (1 / √y) / y ^ 2) =
      ∫ s in (0 : ℝ)..b, 2 * s * g s := by
  rw [← integral_Ici_eq_integral_Ioi, ← height_image hb,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc (deriv_height b)
      (height_inj b), intervalIntegral.integral_of_le hb.le]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ hs ↦ jacobian g hs.1)

/-- The width-one cusp density, with the normalization separated out. -/
theorem normalized_integral (hb : 0 < b) (g : ℝ → ℝ) :
    3 / π * (∫ y : ℝ in Ioi (1 / b ^ 2), g (1 / √y) / y ^ 2) =
      ∫ s in (0 : ℝ)..b, 6 * s / π * g s := by
  rw [height_integral hb, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  ring

/-- The actual horizontal section is included in the iterated integral. -/
theorem cusp_integral (hb : 0 < b) (hb1 : b ≤ 1) (g : ℝ → ℝ) :
    3 / π * (∫ y : ℝ in Ioi (1 / b ^ 2), ∫ _x in slice y, g (1 / √y) / y ^ 2) =
      ∫ s in (0 : ℝ)..b, 6 * s / π * g s := by
  rw [← normalized_integral hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy1 : 1 ≤ y := (one_le_div (pow_pos hb 2)).mpr (pow_le_one₀ hb.le hb1) |>.trans hy.le
  dsimp only
  rw [setIntegral_const, slice_width hy1, one_smul]

private theorem gap_pos (hx : x ∈ Icc (-(1/2) : ℝ) (1/2)) : 0 < 1 - x ^ 2 := by
  have h : x ^ 2 ≤ (1/2 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]; exact abs_le.mpr hx)
  linarith

/-- The complementary slicing, in the height variable, for the whole domain. -/
theorem vertical_slice (hx : x ∈ Icc (-(1/2) : ℝ) (1/2)) :
    {y : ℝ | 0 < y ∧ x ∈ slice y} = Ici (√(1 - x ^ 2)) := by
  have hs := Real.sqrt_pos.mpr (gap_pos hx)
  ext y
  change (0 < y ∧ 1 ≤ x ^ 2 + y ^ 2 ∧ |x| ≤ 1 / 2) ↔ √(1 - x ^ 2) ≤ y
  constructor
  · rintro ⟨hy, hxy, _⟩
    exact (Real.sqrt_le_iff).mpr ⟨hy.le, by linarith⟩
  · intro hy
    exact ⟨hs.trans_le hy, by linarith [(Real.sqrt_le_iff.mp hy).2], abs_le.mpr hx⟩

/-- Integrate the hyperbolic area element from a fixed positive height. -/
theorem vertical_integral (hy : 0 < y) :
    (∫ t in Ici y, 1 / t ^ 2) = 1 / y := by
  have h := height_integral (show 0 < 1 / √y by positivity) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [invert_length hy, intervalIntegral.integral_const_mul _ (fun s : ℝ ↦ s),
    integral_id, div_pow, one_pow, sq_sqrt hy.le] at h
  rw [integral_Ici_eq_integral_Ioi, h]
  ring

/-- The closed standard modular domain has iterated hyperbolic area π/3. -/
theorem domain_area :
    (∫ x in (-(1/2) : ℝ)..1/2, ∫ y in {t : ℝ | 0 < t ∧ x ∈ slice t}, 1 / y ^ 2) =
      π / 3 := by
  have hab : (-(1/2) : ℝ) ≤ 1/2 := by norm_num
  have hi : IntervalIntegrable (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) volume (-(1/2)) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div
      (show Continuous (fun x : ℝ ↦ √(1 - x ^ 2)) by fun_prop).continuousOn
      (fun _ hx ↦ (Real.sqrt_pos.mpr (gap_pos hx)).ne')
  have hd : ∀ x ∈ Icc (-(1/2) : ℝ) (1/2), HasDerivAt arcsin (1 / √(1-x^2)) x := by
    intro x hx
    exact Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  have hhalf : arcsin (1/2) = π/6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  calc
    _ = ∫ x in (-(1/2) : ℝ)..1/2, 1 / √(1-x^2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      dsimp only
      rw [vertical_slice hx, vertical_integral (Real.sqrt_pos.mpr (gap_pos hx))]
    _ = arcsin (1/2) - arcsin (-(1/2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hab]; exact hd) hi
    _ = π / 3 := by rw [arcsin_neg, hhalf]; ring

/-- A direct normalization check on every width-one tail. -/
theorem cusp_mass (hb : 0 < b) (hb1 : b ≤ 1) :
    3 / π * (∫ y : ℝ in Ioi (1 / b ^ 2), ∫ _x in slice y, 1 / y ^ 2) =
      3 * b ^ 2 / π := by
  have h : 1 ≤ 1 / b ^ 2 := (one_le_div (pow_pos hb 2)).mpr (pow_le_one₀ hb.le hb1)
  have he : (∫ y : ℝ in Ioi (1 / b ^ 2), ∫ _x in slice y, 1 / y ^ 2) =
      ∫ y : ℝ in Ioi (1 / b ^ 2), 1 / y ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [setIntegral_const, slice_width (h.trans hy.le), one_smul]
  rw [he, ← integral_Ici_eq_integral_Ioi, vertical_integral (zero_lt_one.trans_le h),
    one_div_one_div]
  ring

end

end GrossCrossings.Directional.SignFiberHaarDensity
