import GrossCrossings.Directional.WindowDensityDirichlet
import GrossCrossings.Directional.WindowDensityTaylor

/-!
# First moments of the recursive simplex law
-/

namespace GrossCrossings.Directional.WindowDensity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section

private theorem beta_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in Ioo (0 : ℝ) 1, betaPDF a b u = 1 := by
  have h := lintegral_betaPDF_eq_one ha hb
  rw [lintegral_betaPDF] at h
  exact Eq.trans (setLIntegral_congr_fun measurableSet_Ioo fun _ hu =>
    betaPDF_of_pos_lt_one hu.1 hu.2) h

theorem beta_first {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in Ioo (0 : ℝ) 1, betaPDF a b u * ENNReal.ofReal u =
      ENNReal.ofReal (a / (a + b)) := by
  have hB : beta (a + 1) b = a / (a + b) * beta a b := by
    rw [beta, beta, show a + 1 + b = a + b + 1 by ring, Real.Gamma_add_one ha.ne',
      Real.Gamma_add_one (add_pos ha hb).ne']
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (a / (a + b)) * betaPDF (a + 1) b u := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hx := hu.1
      have hy := sub_pos.mpr hu.2
      have hβ := beta_pos ha hb
      rw [betaPDF_of_pos_lt_one hx hu.2, betaPDF_of_pos_lt_one hx hu.2, hB,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [add_sub_cancel_right, Real.rpow_sub_one hx.ne']
      field_simp
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (betaPDF (a + 1) b) from
        (measurable_betaPDFReal _ _).ennreal_ofReal), beta_unit (by positivity) hb, mul_one]

theorem beta_complement {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in Ioo (0 : ℝ) 1, betaPDF a b u * ENNReal.ofReal (1 - u) =
      ENNReal.ofReal (b / (a + b)) := by
  have hB : beta a (b + 1) = b / (a + b) * beta a b := by
    rw [beta, beta, ← add_assoc a b 1, Real.Gamma_add_one hb.ne',
      Real.Gamma_add_one (add_pos ha hb).ne']
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (b / (a + b)) * betaPDF a (b + 1) u := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hx := hu.1
      have hy := sub_pos.mpr hu.2
      have hβ := beta_pos ha hb
      rw [betaPDF_of_pos_lt_one hx hu.2, betaPDF_of_pos_lt_one hx hu.2, hB,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [add_sub_cancel_right, Real.rpow_sub_one hy.ne']
      field_simp
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (betaPDF a (b + 1)) from
        (measurable_betaPDFReal _ _).ennreal_ofReal), beta_unit ha (by positivity), mul_one]

variable {n : ℕ}

private theorem sum_pos (hn : 1 ≤ n) : 0 < exponent n + 1 := by
  have hv : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold exponent
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  positivity

private theorem dim_step (hn : 1 ≤ n) : flat (n + 1) = extendFlat (flat n) := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem mean_lintegral (hn : 1 ≤ n) (i : Fin n) :
    ∫⁻ w, ENNReal.ofReal (w i) ∂weighted (flat n) =
      ENNReal.ofReal (((i.val : ℝ) + 2) / 2 / (exponent n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num [weighted, flat, simplexWeight, exponent]
  | succ n hn ih =>
    have := flat_probability hn
    have ha : 0 < (n : ℝ) / 2 + 1 := by positivity
    have hb := sum_pos hn
    have hs : exponent (n + 1) + 1 = ((n : ℝ) / 2 + 1) + (exponent n + 1) := by
      unfold exponent
      rw [Nat.cast_succ]
      ring
    rw [dim_step hn, hs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [extendFlat_moment hn (flat_simplex n) (f := fun _ => 1) measurable_const
        (g := fun u => ENNReal.ofReal u) measurable_id.ennreal_ofReal
        (k := fun w => ENNReal.ofReal (w (Fin.last n)))
        (measurable_pi_apply _).ennreal_ofReal
        (by intros; simp [extendPoint])]
      rw [beta_first ha hb, Fin.val_last,
        show ((n : ℝ) + 2) / 2 = n / 2 + (1 : ℝ) by ring]
      simp
    · rw [extendFlat_moment hn (flat_simplex n)
        (f := fun w => ENNReal.ofReal (w j)) (measurable_pi_apply _).ennreal_ofReal
        (g := fun u => ENNReal.ofReal (1 - u)) (measurable_const.sub measurable_id).ennreal_ofReal
        (k := fun w => ENNReal.ofReal (w j.castSucc)) (measurable_pi_apply _).ennreal_ofReal
        (by
          intro w u hw _
          simp only [extendPoint, Fin.snoc_castSucc, mul_comm (1 - u), ENNReal.ofReal_mul (hw.1 j)])]
      rw [beta_complement ha hb, ih, Fin.val_castSucc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

theorem flat_moment (hn : 1 ≤ n) (i : Fin n) :
    ∫ w, w i ∂weighted (flat n) = ((i.val : ℝ) + 2) / 2 / (exponent n + 1) := by
  have h : ∀ᵐ w ∂weighted (flat n), simplex w :=
    (withDensity_absolutelyContinuous (flat n) _).ae_le (flat_simplex n)
  have hb := sum_pos hn
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun w : Fin n → ℝ => w i)
    (h.mono fun _ hw => hw.1 i) (measurable_pi_apply i).aestronglyMeasurable,
    mean_lintegral hn, ENNReal.toReal_ofReal (by positivity)]

theorem flat_taylor (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) (hu : 2 * s ≤ 1) (hsn : n * s ≤ 1) :
    1 + s * firstCorrection n ≤ correction (weighted (flat n)) s ∧
      correction (weighted (flat n)) s ≤
        1 + s * firstCorrection n + ((n : ℝ) ^ 2 + n / 2) * s ^ 2 := by
  have := flat_probability hn
  have h : ∀ᵐ w ∂weighted (flat n), simplex w :=
    (withDensity_absolutelyContinuous (flat n) _).ae_le (flat_simplex n)
  exact correction_taylor _ hn h (flat_moment hn) hs hu hsn

end
end GrossCrossings.Directional.WindowDensity
