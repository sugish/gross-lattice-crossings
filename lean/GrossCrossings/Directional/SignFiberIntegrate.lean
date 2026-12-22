import GrossCrossings.Directional.SignFiberArc
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating a single-fiber estimate over the cusp

Sections 4–5 of `poisson-fiber-law.md`. Here u is the disk radius, a the
cutoff for z = s/u and B the multiplicity (M times the free-sign weight).
We use the Haar density 6s/π as a given weight on the interval in question.
The Fubini argument, substitution and polynomial error integral are exact.
-/

namespace GrossCrossings.Directional.SignFiberIntegrate

open MeasureTheory Real Set Function SignFiberClipped SignFiberArc
open scoped Interval

noncomputable section

variable {u a B η ε : ℝ} {r : ℕ}

private def kernel (r : ℕ) (z y : ℝ) : ℝ := z ^ 2 * profile z r y

private theorem kernel_int (a : ℝ) (r : ℕ) :
    Integrable (uncurry (kernel r))
      ((volume.restrict (Ioc (0 : ℝ) a)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
  have hm : Measurable (uncurry (kernel r)) := by
    unfold uncurry kernel profile width
    fun_prop
  refine (integrable_const (a ^ 2)).mono' hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  have hz : p.1 ∈ Ioc 0 a := hp.1
  have hb := profile_mem hz.1 r p.2
  rw [Real.norm_eq_abs]
  change |p.1 ^ 2 * profile p.1 r p.2| ≤ a ^ 2
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hb.1)]
  exact (mul_le_of_le_one_right (sq_nonneg _) hb.2).trans (pow_le_pow_left₀ hz.1.le hz.2 _)

/-- Averaged profile with the Jacobian factor z². -/
def block (r : ℕ) (z : ℝ) : ℝ :=
  ∫ y in Ioc (-1 : ℝ) 1, kernel r z y

theorem block_eq (r : ℕ) (z : ℝ) :
    block r z = z ^ 2 * ∫ y in (-1 : ℝ)..1, profile z r y := by
  unfold block kernel
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_const_mul]

theorem block_integrable (ha : 0 ≤ a) (r : ℕ) :
    IntervalIntegrable (block r) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  exact (kernel_int a r).integral_prod_left

/-- This identifies the z-first and y-first definitions of the cumulative
contribution on every finite interval, including the zero cutoff. -/
theorem block_integral (ha : 0 ≤ a) (r : ℕ) :
    (∫ z in (0 : ℝ)..a, block r z) = π * K r a := by
  unfold block K
  rw [intervalIntegral.integral_of_le ha, integral_integral_swap (f := kernel r) (kernel_int a r),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul]
  simp only [kernel, profile, clippedSection, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

/-- The ideal conditional mean from the arc comparison. -/
def ideal (u : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  u * s * ∫ y in (-1 : ℝ)..1, profile (s / u) r y

def weighted (B : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ := 6 * s / π * B * F s

private theorem change_scale (hu : 0 < u) (B : ℝ) (r : ℕ) :
    weighted B (ideal u r) = fun s ↦ (6 * B * u ^ 3 / π) * block r (s / u) := by
  ext s
  rw [block_eq]
  unfold weighted ideal
  field_simp

theorem ideal_integrable (hu : 0 < u) (ha : 0 ≤ a) (B : ℝ) (r : ℕ) :
    IntervalIntegrable (weighted B (ideal u r)) volume 0 (u * a) := by
  rw [change_scale hu]
  apply IntervalIntegrable.const_mul
  simpa only [div_eq_mul_inv, inv_inv, zero_mul, mul_comm a u] using
    (block_integrable ha r).comp_mul_right (c := u⁻¹)

/-- The density and h = us give a fourth power of the radius. -/
theorem main_integral (hu : 0 < u) (ha : 0 ≤ a) (B : ℝ) (r : ℕ) :
    (∫ s in (0 : ℝ)..u * a, weighted B (ideal u r) s) = 6 * B * u ^ 4 * K r a := by
  rw [change_scale hu, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (block r) hu.ne', zero_div,
    mul_div_cancel_left₀ _ hu.ne', smul_eq_mul, block_integral ha]
  field_simp

/-- Explicit integrated error. The horizontal term has degree three in a
because the vertical test has to pass before this error is incurred. -/
def cost (u a B η ε : ℝ) : ℝ :=
  B / π * (4 * η * u ^ 4 * a ^ 3 + 3 * (1 + η) * ε * u ^ 2 * a ^ 2)

theorem error_integral (u a B η ε : ℝ) :
    (∫ s in (0 : ℝ)..u * a, 6 * s / π * B * (η * (2 * (u * s) + ε) + ε)) =
      cost u a B η ε := by
  have h (s : ℝ) : 6 * s / π * B * (η * (2 * (u * s) + ε) + ε) =
      (12 * B * η * u / π) * s ^ 2 + (6 * B * ε * (1 + η) / π) * s := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_add
        ((show Continuous (fun s : ℝ ↦ (12 * B * η * u / π) * s ^ 2) by fun_prop).intervalIntegrable ..)
        ((show Continuous (fun s : ℝ ↦ (6 * B * ε * (1 + η) / π) * s) by fun_prop).intervalIntegrable ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id]
  unfold cost
  norm_num
  ring

/-- Integrate a pointwise estimate on the open-left interval. No value
of the model is prescribed at s = 0. -/
theorem integrated_bound {F : ℝ → ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hF : IntervalIntegrable (weighted B F) volume 0 (u * a))
    (hd : ∀ s ∈ Ioc 0 (u * a),
      |F s - ideal u r s| ≤ η * (2 * (u * s) + ε) + ε) :
    |(∫ s in (0 : ℝ)..u * a, weighted B F s) - 6 * B * u ^ 4 * K r a| ≤
      cost u a B η ε := by
  rw [← main_integral hu ha, ← intervalIntegral.integral_sub hF (ideal_integrable hu ha B r),
    ← error_integral, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le (mul_nonneg hu.le ha)
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    have hc : 0 ≤ 6 * s / π * B :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs.1.le) pi_pos.le) hB
    unfold weighted
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hd s hs) hc
  · exact (show Continuous (fun s : ℝ ↦ 6 * s / π * B * (η * (2 * (u * s) + ε) + ε))
      by fun_prop).intervalIntegrable _ _

/-- Equation (4) integrated with multiplicity B = M w^j and the density 6s/π.
The horizontal estimate and the vertical arc discrepancy are conditional
inputs for each positive s. Integrability in s is assumed for the weighted
actual means. The product x² times w^j/M gives the contribution of one
choice of the free coordinates before averaging over that choice. -/
theorem arc_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M x w : ℝ} (j : ℕ) (hM : 0 < M) (hw : 0 ≤ w) (hu : 0 < u)
    (hu2 : u ^ 2 = x / (π * M)) (ha : 0 ≤ a) (hr : 0 < r) (hη : 0 ≤ η)
    (v F : ℝ → Ω → ℝ)
    (hv : ∀ s ∈ Ioc 0 (u * a), Measurable (v s))
    (hF : ∀ s ∈ Ioc 0 (u * a), Integrable (F s) μ)
    (hi : IntervalIntegrable (weighted (M * w ^ j) (fun s ↦ ∫ ω, F s ω ∂μ))
      volume 0 (u * a))
    (hd : ∀ s ∈ Ioc 0 (u * a), ArcBound μ (v s) (u * s) ε)
    (hin : ∀ s ∈ Ioc 0 (u * a), ∀ ω, |v s ω| ≤ u * s →
      |F s ω - profile (s / u) r (v s ω / (u * s))| ≤ η)
    (hout : ∀ s ∈ Ioc 0 (u * a), ∀ ω, u * s < |v s ω| → F s ω = 0) :
    |(∫ s in (0 : ℝ)..u * a, 6 * s / π * (M * w ^ j) * ∫ ω, F s ω ∂μ) -
      6 / π ^ 2 * x ^ 2 * (w ^ j / M) * K r a| ≤ cost u a (M * w ^ j) η ε := by
  have hmain : 6 / π ^ 2 * x ^ 2 * (w ^ j / M) = 6 * (M * w ^ j) * u ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]
    field_simp
  rw [hmain]
  refine integrated_bound hu ha (by positivity) hi ?_
  intro s hs
  exact fiber_compare (hv s hs) (hF s hs) (mul_pos hu hs.1) (div_pos hs.1 hu) hr hη
    (hd s hs) (hin s hs) (hout s hs)

end

end GrossCrossings.Directional.SignFiberIntegrate
