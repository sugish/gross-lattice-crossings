import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalized determinant density at the first full-rank window

The paper computes the probability via the product of independent beta
variables. Here we prove the two-sided estimate and the asymptotic
directly from the resulting simplex integral. No density estimate,
exchange of limits or positivity of the integrand is assumed.
The disintegration, Haar normalization and geometric count remain
separate inputs in the identification with a lattice probability.
-/

namespace GrossCrossings.Directional.WindowDensity

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Zero-based index i corresponds to beta exponent i / 2. -/
def tilt (z : ℝ) : ℝ := if z = 0 then 1 else (Real.exp z - 1) / z

theorem tilt_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ tilt z ∧ tilt z ≤ Real.exp z := by
  rcases hz.eq_or_lt with h | h
  · simp [← h, tilt]
  rw [tilt, if_neg h.ne']
  constructor
  · rw [le_div_iff₀ h]
    linarith [Real.add_one_le_exp z]
  · rw [div_le_iff₀ h]
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
    linarith

variable {n : ℕ}

def simplex (w : Fin n → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def kernel (s : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, tilt (2 * s * w i) ^ ((i.val : ℝ) / 2)

theorem kernel_bounds {s : ℝ} (hs : 0 ≤ s) {w : Fin n → ℝ} (hw : simplex w) :
    1 ≤ kernel s w ∧ kernel s w ≤ Real.exp (((n : ℝ) - 1) * s) := by
  have hi (i : Fin n) := tilt_bounds (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
    (hw.1 i))
  have hlo (i : Fin n) : 1 ≤ tilt (2 * s * w i) ^ ((i.val : ℝ) / 2) :=
    Real.one_le_rpow (hi i).1 (by positivity)
  refine ⟨Finset.one_le_prod (fun i _ => hlo i), ?_⟩
  calc
    _ ≤ ∏ i : Fin n, Real.exp ((((n : ℝ) - 1) * s) * w i) := by
      apply Finset.prod_le_prod (fun i _ => le_trans zero_le_one (hlo i))
      intro i _
      have hval : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      have hle := mul_le_mul_of_nonneg_right
        (show (i.val : ℝ) ≤ (n : ℝ) - 1 by linarith) (mul_nonneg hs (hw.1 i))
      calc
        _ ≤ Real.exp (2 * s * w i) ^ ((i.val : ℝ) / 2) :=
          Real.rpow_le_rpow (le_trans zero_le_one (hi i).1) (hi i).2 (by positivity)
        _ ≤ _ := by rw [← Real.exp_mul, Real.exp_le_exp]; linarith
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum, hw.2, mul_one]

theorem measurable_kernel (s : ℝ) : Measurable (kernel (n := n) s) := by
  have ht : Measurable tilt := by
    unfold tilt
    exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
      ((Real.continuous_exp.measurable.sub measurable_const).div measurable_id)
  unfold kernel
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Real.continuous_rpow_const (q := (i.val : ℝ) / 2) (by positivity)).measurable.comp
      (ht.comp (measurable_const.mul (measurable_pi_apply i)))

variable (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]

def correction (s : ℝ) : ℝ := ∫ w, kernel s w ∂μ

theorem correction_bounds (hw : ∀ᵐ w ∂μ, simplex w) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ correction μ s ∧ correction μ s ≤ Real.exp (((n : ℝ) - 1) * s) := by
  have hint : Integrable (kernel s) μ := by
    refine (integrable_const (Real.exp (((n : ℝ) - 1) * s))).mono'
      (measurable_kernel s).aestronglyMeasurable ?_
    filter_upwards [hw] with w h
    obtain ⟨hl, hu⟩ := kernel_bounds hs h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hl)] using hu
  unfold correction
  constructor
  · have h := integral_mono_ae (integrable_const (1 : ℝ)) hint
      (hw.mono fun _ h => (kernel_bounds hs h).1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono_ae hint (integrable_const (Real.exp (((n : ℝ) - 1) * s)))
      (hw.mono fun _ h => (kernel_bounds hs h).2)
    simpa only [integral_const, probReal_univ, one_smul] using h

/-- Dimension-dependent power in the edge law. -/
def exponent (n : ℕ) : ℝ := ((n : ℝ) - 1) * ((n : ℝ) + 4) / 4

/-- z denotes b^n - 1. The constant C includes the Haar and basis factors. -/
def profile (C z : ℝ) : ℝ :=
  C * Real.log (1 + z) ^ exponent n * correction μ (Real.log (1 + z))

theorem profile_bounds (hw : ∀ᵐ w ∂μ, simplex w) {z C : ℝ} (hz : 0 ≤ z) (hC : 0 ≤ C) :
    C * Real.log (1 + z) ^ exponent n ≤ profile μ C z ∧
      profile μ C z ≤ C * Real.log (1 + z) ^ exponent n *
        Real.exp (((n : ℝ) - 1) * Real.log (1 + z)) := by
  have hs := Real.log_nonneg (show 1 ≤ 1 + z by linarith)
  obtain ⟨hl, hu⟩ := correction_bounds μ hw hs
  have hnon := mul_nonneg hC (Real.rpow_nonneg hs (exponent n))
  exact ⟨le_mul_of_one_le_right hnon hl, mul_le_mul_of_nonneg_left hu hnon⟩

theorem log_ratio :
    Tendsto (fun z : ℝ => Real.log (1 + z) / z) (𝓝[>] 0) (𝓝 1) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hlo : Tendsto (fun z : ℝ => 2 / (z + 2)) (𝓝[>] 0) (𝓝 1) := by
    convert! (tendsto_const_nhds (x := (2 : ℝ))).div
      (hz.add_const 2) (by norm_num) using 1
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z h
    have hp : 0 < z := h
    rw [le_div_iff₀ hp, div_mul_eq_mul_div]
    exact Real.le_log_one_add_of_nonneg hp.le
  · filter_upwards [self_mem_nhdsWithin] with z h
    have hp : 0 < z := h
    rw [div_le_iff₀ hp]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)]

theorem profile_limit (hw : ∀ᵐ w ∂μ, simplex w) (C : ℝ) :
    Tendsto (fun z : ℝ => profile μ C z / z ^ exponent n) (𝓝[>] 0) (𝓝 C) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hs : Tendsto (fun z : ℝ => Real.log (1 + z)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hz.const_add 1).log (by norm_num)
  have ha : Tendsto (fun z : ℝ => correction μ (Real.log (1 + z))) (𝓝[>] 0) (𝓝 1) := by
    have he : Tendsto (fun z : ℝ => Real.exp (((n : ℝ) - 1) * Real.log (1 + z)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
        (hs.const_mul ((n : ℝ) - 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z h
      have hp : 0 < z := h
      exact (correction_bounds μ hw (Real.log_nonneg (by linarith : 1 ≤ 1 + z))).1
    · filter_upwards [self_mem_nhdsWithin] with z h
      have hp : 0 < z := h
      exact (correction_bounds μ hw (Real.log_nonneg (by linarith : 1 ≤ 1 + z))).2
  have hb : Tendsto (fun z : ℝ => (Real.log (1 + z) / z) ^ exponent n)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using log_ratio.rpow_const (p := exponent n) (.inl one_ne_zero)
  have hc : Tendsto (fun z : ℝ => C * (Real.log (1 + z) / z) ^ exponent n *
      correction μ (Real.log (1 + z))) (𝓝[>] 0) (𝓝 C) := by
    simpa using (hb.const_mul C).mul ha
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with z h
  have hp : 0 < z := h
  rw [profile, Real.div_rpow (Real.log_nonneg (by linarith : 1 ≤ 1 + z)) hp.le]
  ring

end
end GrossCrossings.Directional.WindowDensity
