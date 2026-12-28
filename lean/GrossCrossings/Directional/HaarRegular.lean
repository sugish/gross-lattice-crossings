import GrossCrossings.Directional.WindowDensityDirichlet

/-!
# Regularity of the determinant slice

The unweighted recursive simplex measure is finite because each new
Jacobian is bounded on the unit interval. For nonnegative arguments
each component lies in the unit interval. We can therefore take the
power of the slice parameter outside the integral and use one constant
dominator on the entire positive half-line. Strict positivity follows
from the probability normalization after weighting.
-/

namespace GrossCrossings.Directional.HaarRegular

open MeasureTheory ProbabilityTheory Set WindowDensity
open scoped ENNReal

noncomputable section

variable {n : ℕ}

private theorem extendFlat_finite (σ : Measure (Fin n → ℝ)) [IsFiniteMeasure σ] :
    IsFiniteMeasure (extendFlat σ) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  let a := 1 / beta ((n : ℝ) / 2 + 1) (exponent n + 1)
  let f := fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal (a * (1 - p.2) ^ (n - 1))
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Real.volume_Ioo]
  have hν : ∀ᵐ u ∂ν, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hb : ∀ᵐ p ∂σ.prod ν, f p ≤ ENNReal.ofReal |a| := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hν] with p hp
    have hu : p.2 ∈ Ioo (0 : ℝ) 1 := hp
    have hlo : 0 ≤ 1 - p.2 := sub_nonneg.mpr hu.2.le
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (le_abs_self a) (pow_nonneg hlo _)).trans
      (mul_le_of_le_one_right (abs_nonneg a)
        (pow_le_one₀ hlo (sub_le_self _ hu.1.le)))
  have : IsFiniteMeasure ((σ.prod ν).withDensity f) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono_ae hb) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact Measure.isFiniteMeasure_map ((σ.prod ν).withDensity f) extendPoint

/-- Finiteness includes the zero measure in dimension zero. -/
theorem flat_finite (n : ℕ) : IsFiniteMeasure (flat n) := by
  induction n with
  | zero => rw [flat]; infer_instance
  | succ k ih =>
    cases k with
    | zero => rw [flat]; infer_instance
    | succ m => exact extendFlat_finite (flat (m + 1))

theorem component_continuous (i : Fin n) : Continuous (component i) := by
  unfold component
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((Real.continuous_rpow_const (q := (i.val : ℝ) / 2) (by positivity)).comp
      (continuous_const.sub (Real.continuous_exp.comp continuous_id.neg)))

theorem component_bounds (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ component i x ∧ component i x ≤ 1 := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have ha : 0 ≤ 1 - Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hb : 1 - Real.exp (-x) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have he : Real.exp (-(((n : ℝ) - i.val) / 2) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hi.le) (by norm_num))) hx)
  exact ⟨mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ha _),
    mul_le_one₀ he (Real.rpow_nonneg ha _) (Real.rpow_le_one ha hb (by positivity))⟩

private theorem prod_bounds {t : ℝ} (ht : 0 < t) {w : Fin n → ℝ} (hw : simplex w) :
    0 ≤ (∏ i : Fin n, component i (t * w i)) ∧
    ‖∏ i : Fin n, component i (t * w i)‖ ≤ 1 := by
  have hi (i : Fin n) := component_bounds i (mul_nonneg ht.le (hw.1 i))
  have hl : 0 ≤ ∏ i : Fin n, component i (t * w i) :=
    Finset.prod_nonneg fun i _ => (hi i).1
  refine ⟨hl, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hl]
  exact Finset.prod_le_one (fun i _ => (hi i).1) (fun i _ => (hi i).2)

private theorem prod_measurable (t : ℝ) :
    Measurable (fun w : Fin n → ℝ => ∏ i : Fin n, component i (t * w i)) :=
  Finset.measurable_fun_prod _ fun i _ =>
    (component_continuous i).measurable.comp (measurable_const.mul (measurable_pi_apply i))

theorem integrand_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => t ^ (n - 1) * ∏ i : Fin n, component i (t * w i)) (flat n) := by
  have := flat_finite n
  apply Integrable.const_mul
  exact (integrable_const (1 : ℝ)).mono' (prod_measurable t).aestronglyMeasurable
    ((flat_simplex n).mono fun _ hw => (prod_bounds ht hw).2)

theorem integrand_nonneg {t : ℝ} (ht : 0 < t) :
    ∀ᵐ w ∂flat n, 0 ≤ t ^ (n - 1) * ∏ i : Fin n, component i (t * w i) :=
  (flat_simplex n).mono fun _ hw => mul_nonneg (pow_nonneg ht.le _) (prod_bounds ht hw).1

theorem sliceDensity_continuousOn (n : ℕ) :
    ContinuousOn (sliceDensity (flat n)) (Ioi 0) := by
  have := flat_finite n
  have hc : ContinuousOn (fun t : ℝ => ∫ w, (∏ i : Fin n, component i (t * w i)) ∂flat n)
      (Ioi 0) := by
    apply continuousOn_of_dominated (bound := fun _ => 1)
    · exact fun t _ => (prod_measurable t).aestronglyMeasurable
    · exact fun _ ht => (flat_simplex n).mono fun _ hw => (prod_bounds ht hw).2
    · exact integrable_const _
    · exact ae_of_all _ fun w => (continuous_finsetProd _ fun i _ =>
        (component_continuous i).comp (continuous_id.mul continuous_const)).continuousOn
  unfold sliceDensity
  simp only [integral_const_mul]
  exact continuousOn_const.mul ((continuousOn_id.pow _).mul hc)

theorem sliceDensity_pos (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 < sliceDensity (flat n) t := by
  have := flat_probability hn
  have hw : ∀ᵐ w ∂weighted (flat n), simplex w :=
    (withDensity_absolutelyContinuous _ _).ae_le (flat_simplex n)
  have hc : 0 < correction (weighted (flat n)) (t / 2) :=
    lt_of_lt_of_le zero_lt_one (correction_bounds _ hw (by positivity)).1
  have hs : 0 < exponent n + 1 := by
    have hi : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hi
    unfold exponent
    positivity
  have hd : 0 < gammaDen n := mul_pos (Real.Gamma_pos_of_pos hs)
    (Finset.prod_pos fun _ _ => Real.Gamma_pos_of_pos (by positivity))
  rw [density_eq hn _ (flat_simplex n) ht, logDensity]
  exact mul_pos (div_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _))
    (pow_pos (Real.Gamma_pos_of_pos (by positivity)) n)) hd) hc

end
end GrossCrossings.Directional.HaarRegular
