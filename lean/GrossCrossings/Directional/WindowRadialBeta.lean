import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp

/-!
# From sections of the unit ball to a beta law

The squared radial coordinate in dimension `d` contributes the power
`d / 2 - 1`, while an `i`-dimensional fiber contributes the power `i / 2`.
We retain an arbitrary test function throughout the change of variables.
The case `i = 0` includes the first column of a random frame.
-/

open MeasureTheory ProbabilityTheory Set Metric Module

namespace GrossCrossings.Directional.WindowRadialBeta

private theorem power {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 0 < d) :
    r * (r ^ 2) ^ ((d : ℝ) / 2 - 1) = r ^ (d - 1) := by
  calc
    _ = r ^ (1 : ℝ) * r ^ ((↑(2 : ℕ) : ℝ) * ((d : ℝ) / 2 - 1)) := by
      rw [Real.rpow_one, Real.rpow_natCast_mul hr.le]
    _ = r ^ ((↑(d - 1) : ℝ)) := by
      rw [← Real.rpow_add hr, Nat.cast_sub hd]
      push_cast
      congr 1
      ring
    _ = _ := Real.rpow_natCast _ _

theorem beta_integral (a b : ℝ) (g : ℝ → ℝ) :
    (∫ u, g u ∂betaMeasure a b) =
      ∫ u in Ioi 0, (betaPDF a b u).toReal * g u := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := betaPDF a b) (measurable_betaPDFReal a b).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  intro x hx
  rw [betaPDF_eq_zero_of_nonpos (le_of_not_gt hx)]
  simp

/-- The substitution `u = r²` in the radial integral, including the Jacobian. -/
theorem radial (d i : ℕ) (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
      (if r < 1 then (1 - r ^ 2) ^ ((i : ℝ) / 2) * g (r ^ 2) else 0)) =
      beta ((d : ℝ) / 2) ((i : ℝ) / 2 + 1) / 2 *
        ∫ u, g u ∂betaMeasure ((d : ℝ) / 2) ((i : ℝ) / 2 + 1) := by
  conv_rhs =>
    rw [beta_integral, ← integral_comp_rpow_Ioi_of_pos (show (0 : ℝ) < 2 by norm_num),
      ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_eq_mul]
  have ha : 0 < (d : ℝ) / 2 := by positivity
  have hb : 0 < (i : ℝ) / 2 + 1 := by positivity
  by_cases h : r < 1
  · have h₂ : r ^ 2 < 1 := by nlinarith
    have h₀ : 0 < r ^ 2 := by positivity
    rw [if_pos h, betaPDF, ENNReal.toReal_ofReal (betaPDFReal_pos h₀ h₂ ha hb).le,
      betaPDFReal, if_pos ⟨h₀, h₂⟩, add_sub_cancel_right, ← power hr hd]
    have hp := (beta_pos ha hb).ne'
    generalize beta ((d : ℝ) / 2) ((i : ℝ) / 2 + 1) = c at hp ⊢
    field_simp
  · have h₂ : 1 ≤ r ^ 2 := by nlinarith
    rw [if_neg h, betaPDF_eq_zero_of_one_le h₂]
    simp

/-- Integrating the section factor over a Haar space of dimension `d`
gives the beta integral times `d vol(B_d) B(d/2, i/2+1)/2`. -/
theorem open_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (i : ℕ) (g : ℝ → ℝ) :
    (∫ x, (if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ ((i : ℝ) / 2) * g (‖x‖ ^ 2) else 0) ∂μ) =
      (finrank ℝ E : ℝ) * μ.real (ball 0 1) *
        (beta ((finrank ℝ E : ℝ) / 2) ((i : ℝ) / 2 + 1) / 2) *
          ∫ u, g u ∂betaMeasure ((finrank ℝ E : ℝ) / 2) ((i : ℝ) / 2 + 1) := by
  rw [integral_fun_norm_addHaar μ
    (fun r => if r < 1 then (1 - r ^ 2) ^ ((i : ℝ) / 2) * g (r ^ 2) else 0)]
  simp only [nsmul_eq_mul, smul_eq_mul]
  rw [radial (finrank ℝ E) i finrank_pos g]
  ring

end GrossCrossings.Directional.WindowRadialBeta
