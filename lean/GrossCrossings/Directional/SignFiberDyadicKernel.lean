import GrossCrossings.Directional.SignFiberCDF

/-!
# Geometric mass above a dyadic threshold

This is the deterministic kernel from the single-fiber calculation. The
threshold is inclusive, even at complete coverage. The rescaled length has
the same normalized profile for every threshold in (0, 1]. Relating this
measure to the law of the actual hit count requires separate estimates.
-/

namespace GrossCrossings.Directional.SignFiberDyadicKernel

open MeasureTheory Real Set SignFiberClipped SignFiberProfile SignFiberCDF
open scoped Real Interval

noncomputable section

/-- The squared length weighted by the inclusive threshold test. -/
def kernel (t h z : ℝ) : ℝ := if t ≤ min 1 (h / z) then z ^ 2 else 0

/-- The contribution of the unit disk through normalized length `Z`. -/
def diskMass (t Z : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, ∫ z in Ioc (0 : ℝ) Z, kernel t (width y) z

variable {t h Z a : ℝ}

/-- The test on positive lengths is exactly a cutoff at chord width divided by t. -/
theorem threshold_iff (ht : 0 < t) (ht' : t ≤ 1) {z : ℝ} (hz : 0 < z) :
    t ≤ min 1 (h / z) ↔ z ≤ h / t := by
  rw [le_min_iff, and_iff_right ht', le_div_iff₀ hz, le_div_iff₀' ht]

/-- Any nonnegative chord, including a degenerate one, and any finite cutoff. -/
theorem integral_chord (ht : 0 < t) (ht' : t ≤ 1) (hZ : 0 ≤ Z) (hh : 0 ≤ h) :
    (∫ z in Ioc (0 : ℝ) Z, kernel t h z) =
      (min (t * Z) h ^ 3 / 3) / t ^ 3 := by
  have he : EqOn (kernel t h) ((Iic (h / t)).indicator (fun z : ℝ => z ^ 2)) (Ioc 0 Z) := by
    intro z hz
    simp only [kernel, threshold_iff ht ht' hz.1, Set.indicator, Set.mem_Iic]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, ← intervalIntegral.integral_of_le (le_min hZ (div_nonneg hh ht.le)),
    integral_pow]
  have hm : min Z (h / t) = min (t * Z) h / t := by
    rw [← min_div_div_right ht.le, mul_div_cancel_left₀ _ ht.ne']
  rw [hm]
  norm_num
  ring

/-- Arbitrary chord spaces with a common bound. The cubic chord integral
also allows the measure to include an angular average. -/
theorem integral_chords {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → ℝ) (ht : 0 < t) (ht' : t ≤ 1) (hZ : 0 ≤ Z)
    (hw : ∀ y, 0 ≤ w y) (hcap : ∀ y, w y ≤ t * Z) :
    (∫ y, (∫ z in Ioc (0 : ℝ) Z, kernel t (w y) z) ∂μ) =
      (∫ y, w y ^ 3 ∂μ) / (3 * t ^ 3) := by
  simp only [integral_chord ht ht' hZ (hw _), min_eq_right (hcap _)]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_div]
  ring

/-- Exact mass for an arbitrary cutoff, expressed through the existing
complete-coverage profile. -/
theorem diskMass_eq (ht : 0 < t) (ht' : t ≤ 1) (hZ : 0 ≤ Z) :
    diskMass t Z = π / t ^ 3 * F (t * Z) := by
  have hw (y : ℝ) : 0 ≤ width y := by unfold width; positivity
  unfold diskMass F
  simp only [integral_chord ht ht' hZ (hw _)]
  rw [intervalIntegral.integral_div]
  field_simp

/-- A cutoff at or beyond 2/t captures the entire geometric contribution. -/
theorem diskMass_full (ht : 0 < t) (ht' : t ≤ 1) (hcap : 2 / t ≤ Z) :
    diskMass t Z = π / t ^ 3 := by
  have hZ : 0 ≤ Z := le_trans (by positivity) hcap
  rw [diskMass_eq ht ht' hZ, F_of_two_le ((div_le_iff₀' ht).mp hcap), mul_one]

/-- In the dyadic band even the fixed cutoff 4 suffices. -/
theorem diskMass_four (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    diskMass t 4 = π / t ^ 3 := by
  have ht₀ : 0 < t := by linarith
  exact diskMass_full ht₀ ht' ((div_le_iff₀ ht₀).mpr (by linarith))

/-- Under the normalized geometric threshold measure, the distribution
function of t times the length has the same density for every threshold. -/
theorem normalized_cdf (ht : 0 < t) (ht' : t ≤ 1) (hcap : 2 / t ≤ Z) (ha : 0 ≤ a) :
    diskMass t (min Z (a / t)) / diskMass t Z =
      ∫ x in (0 : ℝ)..a, density x := by
  have hZ : 0 ≤ Z := le_trans (by positivity) hcap
  rw [diskMass_eq ht ht' (le_min hZ (div_nonneg ha ht.le)), diskMass_full ht ht' hcap,
    mul_div_cancel_left₀ _ (by positivity : π / t ^ 3 ≠ 0), ← F_eq_integral ha]
  rcases le_total (a / t) Z with h | h
  · rw [min_eq_right h, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left h, F_of_two_le ((div_le_iff₀' ht).mp hcap),
      F_of_two_le (le_trans ((div_le_iff₀' ht).mp hcap) ((le_div_iff₀' ht).mp h))]

/-- Combining the geometric mass with the radial factor, the external
label count and a weight b gives the coefficient in the dyadic tail. -/
theorem weighted_mass (ht : 0 < t) (ht' : t ≤ 1) (hcap : 2 / t ≤ Z)
    {M u : ℝ} (hM : 0 < M) (hu : u ^ 2 = 1 / (π * M)) (b : ℝ) (k : ℕ) :
    6 * u ^ 4 / π * diskMass t Z * (M / 2 ^ k) * b =
      6 / π ^ 2 * (b / (M * 2 ^ k)) / t ^ 3 := by
  rw [diskMass_full ht ht' hcap, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
  field_simp

/-- Fourth-moment envelope for the larger fibers. -/
theorem fourth_moment :
    (∫ y in (-1 : ℝ)..1, ∫ z : ℝ in Ioi 0, z ^ 2 * min 1 (width y / z) ^ 4) =
      4 * π := by
  unfold width
  rw [SignFiberSection.integral_disk (r := 4) (by decide)]
  norm_num
  ring

/-- The same envelope holds for every finite cutoff. -/
theorem fourth_moment_le (hZ : 0 ≤ Z) :
    (∫ y in (-1 : ℝ)..1, clippedSection 4 Z (width y)) ≤ 4 * π := by
  have he := (clipped_bounds (r := 4) (by decide) hZ).2
  norm_num at he
  have hf : F Z ≤ 1 := by
    rcases le_total 2 Z with h | h
    · exact (F_of_two_le h).le
    rw [F_eq_integral hZ, ← integral_density]
    exact intervalIntegral.integral_mono_interval le_rfl hZ h
      (Filter.Eventually.of_forall density_nonneg)
      ((show Continuous density by unfold density; fun_prop).intervalIntegrable _ _)
  have hk : K 4 Z ≤ 4 := by linarith
  unfold K at hk
  rwa [one_div, inv_mul_le_iff₀ Real.pi_pos, mul_comm π] at hk

end

end GrossCrossings.Directional.SignFiberDyadicKernel
