import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The truncated mean recovers the strict tail

For a finite measure supported on the nonnegative axis, the right
derivative of the truncated mean at t is the mass strictly above t.
This uses no first moment assumption. In particular a probability law
has exponential strict tail exactly when its truncated mean is 1-exp(-t).
-/

open Set MeasureTheory Filter Topology

namespace GrossCrossings.Directional.Gap
noncomputable section

def truncated (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ y, min y t ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {t x : ℝ}

/-- A right difference quotient, with the gap y held fixed. -/
private def quotient (t x y : ℝ) := (min y x - min y t)/(x-t)

private theorem quotient_bound (h : t < x) (y : ℝ) :
    ‖quotient t x y‖ ≤ 1 := by
  have h₀ : 0 ≤ min y x - min y t := sub_nonneg.mpr (min_le_min le_rfl h.le)
  have h₁ : min y x - min y t ≤ x-t := by
    rcases le_total y t with hy|hy
    · rw [min_eq_left hy,min_eq_left (hy.trans h.le)]
      linarith
    rw [min_eq_right hy]
    linarith only [min_le_right y x]
  rw [quotient, Real.norm_of_nonneg (div_nonneg h₀ (sub_nonneg.mpr h.le))]
  exact (div_le_one (sub_pos.mpr h)).mpr h₁

/-- In particular the difference quotient at an atom y=t is zero. -/
private theorem quotient_limit (t y : ℝ) :
    Tendsto (fun x => quotient t x y) (𝓝[>] t) (𝓝 ((Ioi t).indicator (1 : ℝ → ℝ) y)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge t y with hy|hy
  · filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    rw [indicator_of_mem (show y ∈ Ioi t from hy),quotient,min_eq_right hx.2.le,
      min_eq_right hy.le, div_self (sub_pos.mpr hx.1).ne']
    rfl
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [indicator_of_notMem (show y ∉ Ioi t from not_lt.mpr hy),quotient,
    min_eq_left (hy.trans (le_of_lt hx)),min_eq_left hy,sub_self,zero_div]

private theorem integrable_truncation (hμ : ∀ᵐ y ∂μ, 0 ≤ y) (ht : 0 ≤ t) :
    Integrable (fun y => min y t) μ := by
  apply (integrable_const t).mono' (continuous_id.min continuous_const).aestronglyMeasurable
  filter_upwards [hμ] with y hy
  change ‖min y t‖ ≤ t
  rw [Real.norm_of_nonneg (le_min hy ht)]
  exact min_le_right y t

/-- Bounded truncations give continuity on any compact initial interval. -/
theorem continuous_truncated (hμ : ∀ᵐ y ∂μ, 0 ≤ y) (T : ℝ) :
    ContinuousOn (truncated μ) (Icc 0 T) := by
  apply continuousOn_of_dominated (μ := μ) (F := fun u y : ℝ => min y u)
    (bound := fun _ => T)
  · exact fun _ _ => (continuous_id.min continuous_const).aestronglyMeasurable
  · intro u hu
    filter_upwards [hμ] with y hy
    rw [Real.norm_of_nonneg (le_min hy hu.1)]
    exact (min_le_right y u).trans hu.2
  · exact integrable_const T
  exact Eventually.of_forall fun _ => (continuous_const.min continuous_id).continuousOn

/-- The right derivative at a nonnegative threshold t counts gaps strictly
larger than t, even if there is positive mass at t. -/
theorem truncated_right (hμ : ∀ᵐ y ∂μ, 0 ≤ y) (ht : 0 ≤ t) :
    HasDerivWithinAt (truncated μ) (μ.real (Ioi t)) (Ici t) t := by
  have hd : Tendsto (fun x => ∫ y, quotient t x y ∂μ) (𝓝[>] t)
      (𝓝 (∫ y, (Ioi t).indicator (1 : ℝ → ℝ) y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := quotient t)
      (fun _ => (1:ℝ))
    · apply Eventually.of_forall
      intro x
      have hc : Continuous (quotient t x) := by
        unfold quotient
        exact ((continuous_id.min continuous_const).sub
          (continuous_id.min continuous_const)).div_const _
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Eventually.of_forall (quotient_bound hx)
    · exact integrable_const _
    exact Eventually.of_forall (quotient_limit t)
  rw [integral_indicator_one measurableSet_Ioi] at hd
  rw [← hasDerivWithinAt_Ioi_iff_Ici,
    hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)]
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold quotient
  rw [integral_div,integral_sub (integrable_truncation hμ (ht.trans (le_of_lt hx)))
    (integrable_truncation hμ ht), slope_def_field]
  rfl

theorem truncated_right_value (hμ : ∀ᵐ y ∂μ, 0 ≤ y) (ht : 0 ≤ t) :
    derivWithin (truncated μ) (Ici t) t = μ.real (Ioi t) :=
  (truncated_right hμ ht).derivWithin (uniqueDiffWithinAt_Ici t)

private theorem exp_model (t : ℝ) :
    HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) (Real.exp (-t)) t := by
  simpa using ((hasDerivAt_id' t).neg.exp.const_sub 1)

omit [IsFiniteMeasure μ] in
theorem truncated_zero (hμ : ∀ᵐ y ∂μ, 0 ≤ y) : truncated μ 0 = 0 := by
  have hz : (fun y : ℝ => min y 0) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hμ] with y hy
    exact min_eq_right hy
  exact (integral_congr_ae hz).trans (integral_zero ℝ ℝ)

/-- Characterization by the truncated mean. The argument also works
for finite measures on the nonnegative axis. -/
theorem truncated_exp_iff (hμ : ∀ᵐ y ∂μ, 0 ≤ y) :
    (∀ t : ℝ, 0 ≤ t → truncated μ t = 1 - Real.exp (-t)) ↔
    (∀ t : ℝ, 0 ≤ t → μ.real (Ioi t) = Real.exp (-t)) := by
  constructor
  · intro he t ht
    have hd : HasDerivWithinAt (truncated μ) (Real.exp (-t)) (Ici t) t :=
      (exp_model t).hasDerivWithinAt.congr
        (fun x hx => he x (ht.trans hx)) (he t ht)
    exact (truncated_right_value hμ ht).symm.trans
      (hd.derivWithin (uniqueDiffWithinAt_Ici t))
  intro he t ht
  apply eq_of_has_deriv_right_eq (a := 0) (b := t) (f' := fun x => Real.exp (-x))
    (f := truncated μ) (g := fun x => 1 - Real.exp (-x)) _ _
    (continuous_truncated hμ t) _ _ t ⟨ht, le_rfl⟩
  · intro x hx
    rw [← he x hx.1]
    exact truncated_right hμ hx.1
  · exact fun x _ => (exp_model x).hasDerivWithinAt
  · exact fun x _ => (exp_model x).continuousAt.continuousWithinAt
  simp [truncated_zero hμ]

end
end GrossCrossings.Directional.Gap
