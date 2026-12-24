import GrossCrossings.Directional.WindowBetaProduct
import GrossCrossings.Directional.HaarLogBeta
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Logarithmic determinant law for uniform columns

First transfer the independent beta coordinates through the coordinatewise
negative logarithm. The equality of laws uses positivity almost everywhere
before applying the logarithm of a product. Then collect the individual
densities into one density on the positive orthant.
-/

namespace GrossCrossings.Directional.HaarLogProduct

open MeasureTheory ProbabilityTheory WindowProjection WindowBetaShape
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- Coordinatewise measurable transformations preserve product structure. -/
theorem transform (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ℝ → ℝ) (hg : Measurable g) :
    (Measure.pi μ).map (fun x i => g (x i)) = Measure.pi (fun i => (μ i).map g) := by
  have : ∀ i, IsProbabilityMeasure ((μ i).map g) := fun i =>
    Measure.isProbabilityMeasure_map hg.aemeasurable
  exact (measurePreserving_pi (f := fun _ => g) μ (fun i => (μ i).map g)
    (fun _ => ⟨hg, rfl⟩)).map_eq

/-- Multiplication followed by negative logarithm is addition of negative
logarithms outside a null set of zero coordinates. -/
theorem factor (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 < x) :
    (Measure.pi μ).map (fun x => -Real.log (∏ i, x i)) =
      (Measure.pi (fun i => (μ i).map (fun t => -Real.log t))).map (fun t => ∑ i, t i) := by
  have hg : Measurable (fun t => -Real.log t) := Real.measurable_log.neg
  have hgs : Measurable (fun x : Fin n → ℝ => fun i => -Real.log (x i)) :=
    measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
  have hsum : Measurable (fun t : Fin n → ℝ => ∑ i, t i) := by fun_prop
  rw [← transform μ _ hg, Measure.map_map hsum hgs]
  apply Measure.map_congr
  have ha : ∀ᵐ x ∂Measure.pi μ, ∀ i, 0 < x i :=
    ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ i)
  filter_upwards [ha] with x hx
  change -Real.log (∏ i, x i) = ∑ i, -Real.log (x i)
  rw [Real.log_prod (fun i _ => (hx i).ne'), Finset.sum_neg_distrib]

/-- Tonelli for nonnegative products of functions of separate coordinates. -/
theorem lintegral_fintype_prod (ξ : Fin n → Measure ℝ) [∀ i, SigmaFinite (ξ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ξ) = ∏ i, ∫⁻ y, f i y ∂ξ i := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, lintegral_const]
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by simp,
      Measure.pi_pi, Fin.prod_univ_zero, mul_one]
  | succ n ih =>
    have h := measurePreserving_piFinSuccAbove ξ 0
    simp only [Fin.zero_succAbove] at h
    let F := fun x : Fin n → ℝ => ∏ j : Fin n, f j.succ (x j)
    have hm : Measurable F :=
      Finset.measurable_fun_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    let G := fun z : ℝ × (Fin n → ℝ) => f 0 z.1 * F z.2
    have hg : Measurable G := ((hf 0).comp measurable_fst).mul (hm.comp measurable_snd)
    calc
      _ = ∫⁻ z, G z ∂((ξ 0).prod (Measure.pi fun j : Fin n => ξ j.succ)) := by
        rw [← h.lintegral_comp hg]
        apply lintegral_congr
        intro x
        rw [Fin.prod_univ_succ]
        change _ = f 0 (x 0) * ∏ j : Fin n, f j.succ (x (Fin.succAbove 0 j))
        simp only [Fin.zero_succAbove]
      _ = _ := by
        unfold G
        rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable]
        unfold F
        rw [ih (fun j => ξ j.succ) (fun j => f j.succ) (fun j => hf j.succ),
          Fin.prod_univ_succ (n := n)]

/-- Combine probability densities over a finite product of sigma-finite
reference measures. -/
theorem density (ξ : Fin n → Measure ℝ) [∀ i, SigmaFinite (ξ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsProbabilityMeasure ((ξ i).withDensity (f i))] :
    Measure.pi (fun i => (ξ i).withDensity (f i)) =
      (Measure.pi ξ).withDensity (fun t => ∏ i, f i (t i)) := by
  apply Measure.pi_eq
  intro S hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [lintegral_fintype_prod _ _ hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The law of minus log of the squared determinant, including n = 0. -/
theorem determinant (e : OrthonormalBasis (Fin n) ℝ E) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).map
        (fun v => -Real.log ((e.toBasis.det v)^2)) =
      ((Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioi (0 : ℝ)))).withDensity
        (fun t => ∏ i : Fin n, ENNReal.ofReal
          ((1 / beta (first n i) (second i)) * WindowDensity.component i (t i)))).map
        (fun t => ∑ i, t i) := by
  let μ := fun i : Fin n => betaMeasure (first n i) (second i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    apply isProbabilityMeasureBeta
    · unfold first
      have : 0 < n - i.val := Nat.sub_pos_of_lt i.isLt
      positivity
    · unfold second
      positivity
  have hl : Measurable (fun x => -Real.log x) := Real.measurable_log.neg
  have hd : Measurable (fun v : Fin n → E => (e.toBasis.det v)^2) := by
    have he : (fun v : Fin n → E => (e.toBasis.det v)^2) =
        (fun v => ∏ i, WindowBetaProduct.factors i v) := by
      funext v
      rw [← sq_abs, WindowQR.abs_det e v, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [WindowQR.residual_projection]
      rfl
    rw [he]
    exact Finset.measurable_fun_prod _ fun i _ => WindowProjectionMeasurable.residual_sq i
  have hp : Measurable (fun x : Fin n → ℝ => ∏ i, x i) := by fun_prop
  have h := congrArg (fun ξ : Measure ℝ => ξ.map (fun x => -Real.log x))
    (WindowBetaProduct.determinant e)
  simp only [Measure.map_map hl hd, Measure.map_map hl hp, Function.comp_def] at h
  refine h.trans ((factor μ (fun i => (HaarLogBeta.support n i).mono fun _ hx => hx.1)).trans ?_)
  let ξ := fun _ : Fin n => volume.restrict (Set.Ioi (0 : ℝ))
  let f := fun (i : Fin n) (t : ℝ) => ENNReal.ofReal
    ((1 / beta (first n i) (second i)) * WindowDensity.component i t)
  have hg : (fun i => (μ i).map (fun x => -Real.log x)) =
      (fun i => (ξ i).withDensity (f i)) := funext (HaarLogBeta.law n)
  have : ∀ i, IsProbabilityMeasure ((ξ i).withDensity (f i)) := fun i =>
    (congrFun hg i) ▸ (Measure.isProbabilityMeasure_map (μ := μ i) hl.aemeasurable)
  rw [hg, density ξ f (HaarLogBeta.measurable_density n)]

end

end GrossCrossings.Directional.HaarLogProduct
