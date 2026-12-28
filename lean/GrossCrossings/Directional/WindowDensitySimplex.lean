import GrossCrossings.Directional.WindowDensityConstant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Factoring the determinant convolution on a simplex

Start with the convolution in logarithmic coordinates and the
Jacobian t^(n-1). The base measure σ is flat coordinate volume on
the simplex times Γ(α+1) / ∏ Γ(βᵢ) in the application.
Only support and normalization after weighting are needed for
the limit. Slice disintegration and the Dirichlet integral giving
this normalization are external.
-/

namespace GrossCrossings.Directional.WindowDensity

open MeasureTheory Filter
open scoped Topology

noncomputable section

variable {n : ℕ}

def component (i : Fin n) (x : ℝ) : ℝ :=
  Real.exp (-(((n : ℝ) - i.val) / 2) * x) *
    (1 - Real.exp (-x)) ^ ((i.val : ℝ) / 2)

theorem component_eq (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    component i x = Real.exp (-(n : ℝ) * x / 2) *
      x ^ ((i.val : ℝ) / 2) * tilt x ^ ((i.val : ℝ) / 2) := by
  have he : 1 - Real.exp (-x) = Real.exp (-x) * x * tilt x := by
    by_cases h : x = 0
    · simp [h]
    rw [tilt, if_neg h, mul_assoc, mul_div_cancel₀ _ h, mul_sub, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  rw [component, he, Real.mul_rpow (mul_nonneg (Real.exp_pos _).le hx)
    (zero_le_one.trans (tilt_bounds hx).1), Real.mul_rpow (Real.exp_pos _).le hx,
    ← Real.exp_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  rw [show -(((n : ℝ) - i.val) / 2) * x + -x * ((i.val : ℝ) / 2) =
    -(n : ℝ) * x / 2 by ring]

def simplexWeight (w : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, w i ^ ((i.val : ℝ) / 2)

theorem simplexWeight_nonneg {w : Fin n → ℝ} (hw : simplex w) :
    0 ≤ simplexWeight w :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw.1 i) _

theorem scale_power (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    t ^ (n - 1) * (∏ i : Fin n, t ^ ((i.val : ℝ) / 2)) = t ^ exponent n := by
  rw [← Real.rpow_sum_of_pos ht (fun i : Fin n => (i.val : ℝ) / 2) Finset.univ,
    ← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub hn, Nat.cast_one]
  have h := beta_sum n
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp_rw [show ∀ i : Fin n, ((i.val : ℝ) + 2) / 2 = (i.val : ℝ) / 2 + 1 from
    fun i => by ring] at h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  congr 1
  linarith

theorem factor_slice (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) {w : Fin n → ℝ} (hw : simplex w) :
    t ^ (n - 1) * (∏ i : Fin n, component i (t * w i)) =
    Real.exp (-(n : ℝ) * t / 2) * t ^ exponent n *
      (simplexWeight w * kernel (t / 2) w) := by
  have hprod : (∏ i : Fin n, component i (t * w i)) =
      ∏ i : Fin n, Real.exp ((-(n : ℝ) * t / 2) * w i) *
        (t ^ ((i.val : ℝ) / 2) * w i ^ ((i.val : ℝ) / 2)) *
        tilt (t * w i) ^ ((i.val : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [component_eq i (mul_nonneg ht.le (hw.1 i)), Real.mul_rpow ht.le (hw.1 i),
      show -(n : ℝ) * (t * w i) / 2 = (-(n : ℝ) * t / 2) * w i by ring]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, ← Finset.mul_sum, hw.2, mul_one, kernel, mul_div_cancel₀ _ two_ne_zero,
    simplexWeight, ← scale_power hn ht]
  ring

/-- A measure on all tuples supported on the simplex, tilted by its monomial. -/
def weighted (σ : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  σ.withDensity fun w => ENNReal.ofReal (simplexWeight w)

theorem weighted_correction (σ : Measure (Fin n → ℝ)) (hw : ∀ᵐ w ∂σ, simplex w) (s : ℝ) :
    correction (weighted σ) s = ∫ w, simplexWeight w * kernel s w ∂σ := by
  have hm : Measurable (simplexWeight (n := n)) := by
    unfold simplexWeight
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Real.continuous_rpow_const (q := (i.val : ℝ) / 2) (by positivity)).measurable.comp
        (measurable_pi_apply i)
  rw [correction, weighted, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hw] with w h
  rw [ENNReal.toReal_ofReal (simplexWeight_nonneg h), smul_eq_mul]

def sliceDensity (σ : Measure (Fin n → ℝ)) (t : ℝ) : ℝ :=
  Real.Gamma (1 + (n : ℝ) / 2) ^ n / gammaDen n *
    ∫ w, t ^ (n - 1) * (∏ i : Fin n, component i (t * w i)) ∂σ

theorem density_eq (hn : 1 ≤ n) (σ : Measure (Fin n → ℝ)) (hw : ∀ᵐ w ∂σ, simplex w)
    {t : ℝ} (ht : 0 < t) : sliceDensity σ t = logDensity (weighted σ) t := by
  have hs := integral_congr_ae (μ := σ) (hw.mono fun _ h => factor_slice hn ht h)
  rw [sliceDensity, hs, integral_const_mul, logDensity, weighted_correction σ hw]
  ring

theorem slice_limit (hn : 1 ≤ n) (σ : Measure (Fin n → ℝ)) [IsProbabilityMeasure (weighted σ)]
    (hw : ∀ᵐ w ∂σ, simplex w) :
    Tendsto (fun z : ℝ => (ballFactor n ^ n * (1 + z) ^ n *
      sliceDensity σ (2 * Real.log (1 + z)) / basisDen n) / z ^ exponent n)
        (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  have hwt : ∀ᵐ w ∂weighted σ, simplex w := (withDensity_absolutelyContinuous σ _).ae_le hw
  apply (density_limit (weighted σ) hwt).congr'
  filter_upwards [self_mem_nhdsWithin] with z h
  have hp : 0 < z := h
  have hh := Real.log_pos (by linarith : 1 < 1 + z)
  rw [density_eq hn σ hw (by positivity : 0 < 2 * Real.log (1 + z))]

end
end GrossCrossings.Directional.WindowDensity
