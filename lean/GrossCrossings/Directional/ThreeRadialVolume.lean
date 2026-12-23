import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Six-dimensional volume of the reduced frame region

Fubini uses the annular-slab section only at nonzero first vectors.
The exceptional slice at the origin need not be empty. Radial integration
takes place in Euclidean three-space with its actual volume measure.
-/

namespace GrossCrossings.Directional.ThreeRadialVolume

open MeasureTheory Real Set
open scoped RealInnerProductSpace

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a b : ℝ}

/-- Ordered frame region before division by the four independent signs. -/
def sector (a b : ℝ) : Set (E × E) :=
  {p | ‖p.1‖ ≤ ‖p.2‖ ∧ 2 * |⟪p.1, p.2⟫| ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ≤ a ∧ ‖p.2‖ ≤ b}

theorem sector_measurable (a b : ℝ) : MeasurableSet (sector a b) := by
  have h₁ : Continuous (fun p : E × E => 2 * |⟪p.1,p.2⟫|) := by fun_prop
  have h₂ : Continuous (fun p : E × E => ‖p.1‖^2) := by fun_prop
  have hs : IsClosed (sector a b) :=
    (isClosed_le continuous_fst.norm continuous_snd.norm).inter
      ((isClosed_le h₁ h₂).inter
        ((isClosed_le continuous_fst.norm (continuous_const (y := a))).inter
          (isClosed_le continuous_snd.norm (continuous_const (y := b)))))
  exact hs.measurableSet

/-- Section volume with a zero value at the single exceptional radius. -/
def profile (a b : ℝ) : ℝ → ℝ :=
  (Ioc 0 a).indicator (fun r => π * r * (b^2 - r^2))

theorem profile_nonneg (hab : a ≤ b) (r : ℝ) : 0 ≤ profile a b r := by
  by_cases hr : r ∈ Ioc 0 a
  · rw [profile, indicator_of_mem hr]
    exact mul_nonneg (mul_nonneg pi_pos.le hr.1.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ hr.1.le (hr.2.trans hab) 2))
  · rw [profile, indicator_of_notMem hr]

private theorem radial_fn (a b : ℝ) :
    (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • profile a b r) =
      (Ioc (0:ℝ) a).indicator (fun r => π * b^2 * r^3 - π * r^5) := by
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  ext r
  by_cases hr : r ∈ Ioc 0 a
  · rw [hd, profile, indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    norm_num
    ring
  · rw [profile, indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]

theorem profile_integrable (a b : ℝ) : Integrable (fun x : E => profile a b ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume (f := profile a b), radial_fn]
  have hc : Continuous (fun r : ℝ => π * b^2 * r^3 - π * r^5) := by fun_prop
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hc.integrableOn_Ioc).integrableOn

/-- Radial integration with the actual three-dimensional sphere constant. -/
theorem radial (ha : 0 ≤ a) (b : ℝ) :
    (∫ x : E, profile a b ‖x‖) = π^2 * (a^4 * b^2 - 2 * a^6 / 3) := by
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  have hb : volume.real (Metric.ball (0 : E) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have h₁ : Continuous (fun r : ℝ => π * b^2 * r^3) := by fun_prop
  have h₂ : Continuous (fun r : ℝ => π * r^5) := by fun_prop
  rw [integral_fun_norm_addHaar volume (profile a b), radial_fn, hd, hb,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-- The input required from the annular-slab computation. -/
def Sections (b : ℝ) : Prop :=
  ∀ x : E, 0 < ‖x‖ → ‖x‖ ≤ b →
    volume {y : E | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫| ≤ ‖x‖^2} =
      ENNReal.ofReal (π * ‖x‖ * (b^2 - ‖x‖^2))

/-- At a zero first vector the slice contains the entire ball. This
single point is ignored using the atomlessness of Lebesgue measure. -/
theorem section_ae (hab : a ≤ b) (hsec : Sections b) :
    ∀ᵐ x : E, volume (Prod.mk x ⁻¹' sector a b) = ENNReal.ofReal (profile a b ‖x‖) := by
  have hn : ∀ᵐ x : E, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx
  have hx' := norm_pos_iff.mpr hx
  by_cases hxa : ‖x‖ ≤ a
  · have h : Prod.mk x ⁻¹' sector a b =
        {y : E | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫| ≤ ‖x‖^2} := by
      ext y
      simp [sector, hxa, and_comm]
    rw [h, hsec x hx' (hxa.trans hab), profile, indicator_of_mem (mem_Ioc.mpr ⟨hx', hxa⟩)]
  · have h : Prod.mk x ⁻¹' sector a b = ∅ := by
      ext y
      simp [sector, hxa]
    rw [h, measure_empty, profile, indicator_of_notMem
      (show ‖x‖ ∉ Ioc 0 a from fun ht => hxa ht.2), ENNReal.ofReal_zero]

/-- Six-dimensional Euclidean volume, with no finiteness assumption. -/
theorem sector_volume (ha : 0 ≤ a) (hab : a ≤ b) (hsec : Sections b) :
    volume (sector a b) = ENNReal.ofReal (π^2 * (a^4 * b^2 - 2 * a^6 / 3)) := by
  have hn : 0 ≤ᵐ[volume] (fun x : E => profile a b ‖x‖) :=
    Filter.Eventually.of_forall fun _ => profile_nonneg hab _
  rw [Measure.volume_eq_prod, Measure.prod_apply (sector_measurable a b),
    lintegral_congr_ae (section_ae hab hsec),
    ← ofReal_integral_eq_lintegral_ofReal (profile_integrable a b) hn, radial ha b]

/-- Alternative form used for the primitive frame average. -/
theorem sector_real (ha : 0 ≤ a) (hab : a ≤ b) (hsec : Sections b) :
    (volume (sector a b)).toReal = 8 * π ^ 2 * ∫ x in (0 : ℝ)..a, x^3 * ∫ y in x..b, y := by
  have hm : 0 ≤ π^2 * (a^4 * b^2 - 2 * a^6 / 3) := by
    rw [← radial ha b]
    exact integral_nonneg (fun _ => profile_nonneg hab _)
  have h (x : ℝ) : x^3 * (∫ y in x..b, y) = b^2/2 * x^3 - 1/2 * x^5 := by
    rw [integral_id]
    ring
  have h₁ : Continuous (fun x : ℝ => b^2/2 * x^3) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => 1/2 * x^5) := by fun_prop
  rw [sector_volume ha hab hsec, ENNReal.toReal_ofReal hm]
  simp_rw [h]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  ring

end

end GrossCrossings.Directional.ThreeRadialVolume
