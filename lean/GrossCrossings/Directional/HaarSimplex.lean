import GrossCrossings.Directional.WindowDensityDirichlet
import GrossCrossings.Directional.WindowBetaShape
import GrossCrossings.Directional.HaarSplit
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Radial decomposition on a positive orthant

The radial parameter is the sum of all coordinates. The measure on the
simplex already contains the product of reciprocal beta integrals, so the
orthant integral carries the inverse of this product.
-/

namespace GrossCrossings.Directional.HaarSimplex

open MeasureTheory ProbabilityTheory Set WindowDensity
open scoped ENNReal

noncomputable section

variable {n : ℕ}

private abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
private abbrev unit : Measure ℝ := volume.restrict (Ioo 0 1)
private abbrev orthant (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => ray)

private def coeff (n : ℕ) : ℝ := 1 / beta ((n : ℝ) / 2 + 1) (exponent n + 1)

private theorem coeff_pos (hn : 1 ≤ n) : 0 < coeff n := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact one_div_pos.mpr (beta_pos (by positivity) (by unfold exponent; positivity))

private theorem corr_succ (hn : 1 ≤ n) :
    WindowBetaShape.correction (n + 1) = WindowBetaShape.correction n * coeff n := by
  unfold WindowBetaShape.correction
  rw [Nat.add_sub_cancel, show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm]
  rw [Finset.prod_range_succ]
  simp [coeff, WindowBetaShape.shape, WindowBetaShape.second, exponent]

theorem correction_pos (hn : 1 ≤ n) : 0 < WindowBetaShape.correction n := by
  induction n, hn using Nat.le_induction with
  | base => simp [WindowBetaShape.correction]
  | succ k h ih => rw [corr_succ h]; exact mul_pos ih (coeff_pos h)

private def jac (n : ℕ) (u : ℝ) := ENNReal.ofReal (coeff n * (1 - u) ^ (n - 1))

private theorem extend_eq (σ : Measure (Fin n → ℝ)) :
    extendFlat σ = ((σ.prod unit).withDensity fun p => jac n p.2).map extendPoint := rfl

theorem flat_sfinite (n : ℕ) : SFinite (flat n) := by
  induction n with
  | zero => rw [flat]; infer_instance
  | succ k ih =>
    cases k with
    | zero => rw [flat]; infer_instance
    | succ k => rw [flat, extend_eq]; infer_instance

private theorem snoc_measurable :
    Measurable (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem prod_last (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂orthant (n + 1)) =
      ∫⁻ v, ∫⁻ y, f (Fin.snoc v y) ∂ray ∂orthant n := by
  have hp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun _ : Fin (n + 1) => ray) (Fin.last n)).symm
  unfold orthant
  rw [← hp.map_eq, lintegral_map hf hp.measurable,
    lintegral_prod_symm' (fun x => f ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm x)) (hf.comp hp.measurable)]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']

private theorem radial_one (f : (Fin 1 → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (WindowBetaShape.correction 1) * (∫⁻ x, f x ∂orthant 1) =
      ∫⁻ t, ENNReal.ofReal (t ^ (1 - 1 : ℕ)) *
        ∫⁻ w, f (fun i => t * w i) ∂flat 1 ∂ray := by
  have hp := (measurePreserving_funUnique ray (Fin 1)).symm
  unfold orthant
  erw [← hp.map_eq, lintegral_map hf hp.measurable]
  simp [WindowBetaShape.correction, flat]
  rfl

private theorem extend_lintegral (hn : 1 ≤ n) (g : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ w, g w ∂flat (n + 1)) =
      ∫⁻ u, jac n u * (∫⁻ w, g (extendPoint (w, u)) ∂flat n) ∂unit := by
  have he : flat (n + 1) = extendFlat (flat n) := by
    cases n with
    | zero => omega
    | succ m => rfl
  have hm : Measurable (fun p : (Fin n → ℝ) × ℝ => jac n p.2) := by
    unfold jac
    fun_prop
  have := flat_sfinite n
  rw [he, extend_eq, lintegral_map hg extendPoint_measurable,
    lintegral_withDensity_eq_lintegral_mul _ hm (g := fun p => g (extendPoint p))
      (hg.comp extendPoint_measurable)]
  simp only [Pi.mul_apply]
  rw [lintegral_prod_symm' (fun p => jac n p.2 * g (extendPoint p))
      (hm.mul (hg.comp extendPoint_measurable))]
  apply lintegral_congr
  intro u
  exact lintegral_const_mul' (jac n u) (fun w => g (extendPoint (w, u))) ENNReal.ofReal_ne_top

private def addTest (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, f (Fin.snoc x y) ∂ray

private def splitTest (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (s y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (n - 1)) * ∫⁻ w, f (Fin.snoc (fun i => s * w i) y) ∂flat n

private theorem addTest_measurable {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (addTest f) :=
  (hf.comp snoc_measurable).lintegral_prod_right'

private theorem splitTest_measurable {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (splitTest f)) := by
  have := flat_sfinite n
  have h : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) =>
      f (Fin.snoc (fun i => p.1.1 * p.2 i) p.1.2)) := by
    exact (hf.comp snoc_measurable).comp
      (show Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) =>
        ((fun i => p.1.1 * p.2 i), p.1.2)) by fun_prop)
  exact ((measurable_fst.pow_const _).ennreal_ofReal).mul h.lintegral_prod_right'

private theorem unsplit {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) (s : ℝ) :
    ENNReal.ofReal (s ^ (n - 1)) * (∫⁻ w, addTest f (fun i => s * w i) ∂flat n) =
      ∫⁻ y, splitTest f s y ∂ray := by
  have := flat_sfinite n
  have h : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      f (Fin.snoc (fun i => s * p.1 i) p.2)) := by
    exact (hf.comp snoc_measurable).comp
      (show Measurable (fun p : (Fin n → ℝ) × ℝ => ((fun i => s * p.1 i), p.2)) by fun_prop)
  unfold addTest splitTest
  rw [lintegral_lintegral_swap h.aemeasurable, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem point_eq (t u : ℝ) (w : Fin n → ℝ) :
    (fun i => t * extendPoint (w, u) i) =
      (Fin.snoc (fun i => t * (1 - u) * w i) (t * u) : Fin (n + 1) → ℝ) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendPoint]
  · simp [extendPoint, mul_assoc]

private theorem jac_identity (hn : 1 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioo 0 1)
    (a : ℝ≥0∞) :
    ENNReal.ofReal (coeff n) * (ENNReal.ofReal t *
      (ENNReal.ofReal ((t * (1-u)) ^ (n-1)) * a)) =
      ENNReal.ofReal (t ^ n) * (jac n u * a) := by
  have hb := coeff_pos hn
  have hc := sub_pos.mpr hu.2
  rw [jac, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_mul (mul_pos hb ht).le, ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_pow, show t ^ n = t ^ (n-1) * t by rw [← pow_succ, Nat.sub_add_cancel hn]]
  congr 2
  ring

private theorem resplit (hn : 1 ≤ n) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (coeff n) *
      (∫⁻ u, ENNReal.ofReal t * splitTest f (t * (1-u)) (t * u) ∂unit) =
      ENNReal.ofReal (t ^ n) * ∫⁻ w, f (fun i => t * w i) ∂flat (n+1) := by
  have hm : Measurable (fun w : Fin (n+1) → ℝ => f (fun i => t * w i)) :=
    hf.comp (show Measurable (fun w : Fin (n+1) → ℝ => fun i => t * w i) by fun_prop)
  rw [extend_lintegral hn _ hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [point_eq]
  exact jac_identity hn ht hu _

/-- Product measure in the orthant decomposes along the sum of all coordinates. -/
theorem radial_mul (hn : 1 ≤ n) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (WindowBetaShape.correction n) *
      (∫⁻ x, f x ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi 0))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) *
        ∫⁻ w, f (fun i => t * w i) ∂flat n := by
  induction n, hn using Nat.le_induction with
  | base => exact radial_one f hf
  | succ n hn ih =>
    change ENNReal.ofReal (WindowBetaShape.correction (n+1)) * (∫⁻ x, f x ∂orthant (n+1)) = _
    rw [corr_succ hn, ENNReal.ofReal_mul (correction_pos hn).le, mul_comm _ (ENNReal.ofReal _),
      mul_assoc, prod_last _ hf, Nat.add_sub_cancel]
    erw [ih (addTest f) (addTest_measurable hf)]
    simp_rw [unsplit hf]
    rw [HaarSplit.split _ (splitTest_measurable hf),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun _ ht => resplit hn hf ht

/-- The unscaled integral, including the reciprocal normalizer. -/
theorem radial (hn : 1 ≤ n) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi 0))) =
      (ENNReal.ofReal (WindowBetaShape.correction n))⁻¹ *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) *
        ∫⁻ w, f (fun i => t * w i) ∂flat n := by
  rw [← radial_mul hn f hf, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (correction_pos hn)).ne'
      ENNReal.ofReal_ne_top, one_mul]

end

end GrossCrossings.Directional.HaarSimplex
