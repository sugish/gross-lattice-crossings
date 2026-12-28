import GrossCrossings.Directional.WindowDensitySimplex
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A normalized simplex integral from one-dimensional beta integrals

The measure flat n is defined by successively appending the last simplex coordinate.
It includes the beta denominators and the powers from the linear rescalings.
After multiplying by the simplex monomial we prove total mass one for
every positive dimension. All coordinates, including the last, are retained.
-/

namespace GrossCrossings.Directional.WindowDensity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section

variable {n : ℕ}

/-- Append a coordinate u, multiplying all existing ones by 1-u. -/
def extendPoint (p : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => (1 - p.2) * p.1 i) p.2

theorem extendPoint_measurable :
    Measurable (extendPoint (n := n)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [extendPoint, Fin.snoc_last]
    exact measurable_snd
  · simp only [extendPoint, Fin.snoc_castSucc]
    exact (measurable_const.sub measurable_snd).mul ((measurable_pi_apply j).comp measurable_fst)

theorem extendPoint_simplex {w : Fin n → ℝ} (hw : simplex w) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    simplex (extendPoint (w, u)) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [extendPoint, Fin.snoc_last]
      exact hu.1.le
    · simp only [extendPoint, Fin.snoc_castSucc]
      exact mul_nonneg (sub_nonneg.mpr hu.2.le) (hw.1 j)
  · rw [Fin.sum_univ_castSucc]
    simp only [extendPoint, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, hw.2]
    ring

private theorem simplex_measurable : MeasurableSet {w : Fin n → ℝ | simplex w} := by
  have h₁ : MeasurableSet {w : Fin n → ℝ | ∀ i, 0 ≤ w i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h₂ : MeasurableSet {w : Fin n → ℝ | ∑ i, w i = 1} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  exact h₁.inter h₂

private def densityWeight (w : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal (simplexWeight w)

private theorem densityWeight_measurable : Measurable (densityWeight (n := n)) := by
  have hm : Measurable (simplexWeight (n := n)) := by
    unfold simplexWeight
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Real.continuous_rpow_const (q := (i.val : ℝ) / 2) (by positivity)).measurable.comp
        (measurable_pi_apply i)
  exact hm.ennreal_ofReal

private def jac (n : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / beta ((n : ℝ) / 2 + 1) (exponent n + 1) * (1 - u) ^ (n - 1))

private theorem jac_measurable (n : ℕ) : Measurable (jac n) := by
  unfold jac
  fun_prop

private def interval : Measure ℝ := volume.restrict (Ioo 0 1)

/-- One more dimension, with the coordinate-volume Jacobian. -/
def extendFlat (σ : Measure (Fin n → ℝ)) : Measure (Fin (n + 1) → ℝ) :=
  ((σ.prod interval).withDensity fun p => jac n p.2).map extendPoint

private theorem product_support {σ : Measure (Fin n → ℝ)} (hw : ∀ᵐ w ∂σ, simplex w) :
    ∀ᵐ p ∂σ.prod interval, simplex p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ u ∂interval, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (Measure.quasiMeasurePreserving_fst.ae hw).and
    (Measure.quasiMeasurePreserving_snd.ae h)

theorem extendFlat_simplex {σ : Measure (Fin n → ℝ)} (hw : ∀ᵐ w ∂σ, simplex w) :
    ∀ᵐ w ∂extendFlat σ, simplex w := by
  unfold extendFlat
  rw [ae_map_iff extendPoint_measurable.aemeasurable simplex_measurable]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (product_support hw).mono fun _ h => extendPoint_simplex h.1 h.2

private theorem exponent_pos (hn : 1 ≤ n) : 0 < exponent n + 1 := by
  have hv : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold exponent
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  positivity

/-- The new monomial and the Jacobian together give a normalized beta factor. -/
private theorem extendWeight (hn : 1 ≤ n) {w : Fin n → ℝ} (hw : simplex w) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    jac n u * densityWeight (extendPoint (w, u)) =
      densityWeight w * betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1) u := by
  have hu' := sub_pos.mpr hu.2
  have hb := beta_pos (show 0 < (n : ℝ) / 2 + 1 by positivity) (exponent_pos hn)
  rw [jac, densityWeight, densityWeight, betaPDF_of_pos_lt_one hu.1 hu.2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (simplexWeight_nonneg hw)]
  congr 1
  have hw' : simplexWeight (extendPoint (w, u)) =
      (∏ i : Fin n, (1 - u) ^ ((i.val : ℝ) / 2)) * simplexWeight w * u ^ ((n : ℝ) / 2) := by
    rw [simplexWeight, Fin.prod_univ_castSucc]
    simp only [extendPoint, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
    unfold simplexWeight
    rw [← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.mul_rpow hu'.le (hw.1 i)
  rw [hw', add_sub_cancel_right, add_sub_cancel_right, ← scale_power hn hu']
  ring

theorem extendFlat_probability (hn : 1 ≤ n) {σ : Measure (Fin n → ℝ)}
    (hw : ∀ᵐ w ∂σ, simplex w) [IsProbabilityMeasure (weighted σ)] :
    IsProbabilityMeasure (weighted (extendFlat σ)) := by
  let _ : SFinite interval := by unfold interval; infer_instance
  have hw₁ : ∫⁻ w, densityWeight w ∂σ = 1 := by
    have h := measure_univ (μ := weighted σ)
    rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have hu₁ : ∫⁻ u, betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1) u ∂interval = 1 := by
    have h := lintegral_betaPDF_eq_one (show 0 < (n : ℝ) / 2 + 1 by positivity) (exponent_pos hn)
    rw [lintegral_betaPDF] at h
    refine Eq.trans ?_ h
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ hu => betaPDF_of_pos_lt_one hu.1 hu.2
  refine ⟨?_⟩
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ w, densityWeight w ∂extendFlat σ) = 1
  rw [extendFlat, lintegral_map densityWeight_measurable extendPoint_measurable,
    lintegral_withDensity_eq_lintegral_mul (σ.prod interval)
      (f := fun p => jac n p.2) ((jac_measurable n).comp measurable_snd)
      (g := fun p => densityWeight (extendPoint p)) (densityWeight_measurable.comp
        extendPoint_measurable)]
  calc
    _ = ∫⁻ p, densityWeight p.1 *
        betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1) p.2 ∂σ.prod interval := by
      apply lintegral_congr_ae
      exact (product_support hw).mono fun _ h => extendWeight hn h.1 h.2
    _ = 1 := by
      have hm : Measurable (betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1)) :=
        (measurable_betaPDFReal _ _).ennreal_ofReal
      rw [lintegral_prod_mul densityWeight_measurable.aemeasurable hm.aemeasurable, hw₁, hu₁, one_mul]

/-- Recursive flat simplex measure with the Dirichlet normalizing factors. -/
def flat : (d : ℕ) → Measure (Fin d → ℝ)
  | 0 => 0
  | 1 => Measure.dirac (fun _ => 1)
  | k + 2 => extendFlat (flat (k + 1))

theorem flat_simplex (n : ℕ) : ∀ᵐ w ∂flat n, simplex w := by
  induction n with
  | zero => simp [flat]
  | succ k ih =>
    cases k with
    | zero => simp [flat, simplex]
    | succ m => exact extendFlat_simplex ih

theorem flat_probability (hn : 1 ≤ n) : IsProbabilityMeasure (weighted (flat n)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨?_⟩
      simp [flat, weighted, simplexWeight]
    | succ m =>
      have := ih (Nat.succ_pos m)
      exact extendFlat_probability (Nat.succ_pos m) (flat_simplex (m + 1))

/-- The convolution limit for the concretely normalized recursive simplex measure. -/
theorem flat_limit (hn : 1 ≤ n) :
    Tendsto (fun z : ℝ => (ballFactor n ^ n * (1 + z) ^ n *
      sliceDensity (flat n) (2 * Real.log (1 + z)) / basisDen n) / z ^ exponent n)
        (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  have := flat_probability hn
  exact slice_limit hn _ (flat_simplex n)

/-- Product test along a recursive split of the simplex, after weighting. -/
theorem extendFlat_moment (hn : 1 ≤ n) {σ : Measure (Fin n → ℝ)}
    (hw : ∀ᵐ w ∂σ, simplex w) {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) {k : (Fin (n+1) → ℝ) → ℝ≥0∞} (hk : Measurable k)
    (hgf : ∀ w u, simplex w → u ∈ Ioo (0 : ℝ) 1 → k (extendPoint (w,u)) = f w * g u) :
    ∫⁻ w, k w ∂weighted (extendFlat σ) = (∫⁻ w, f w ∂weighted σ) *
      ∫⁻ u in Ioo (0 : ℝ) 1, betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1) u * g u := by
  let _ : SFinite interval := by unfold interval; infer_instance
  change ∫⁻ w, k w ∂(extendFlat σ).withDensity densityWeight =
    (∫⁻ w, f w ∂σ.withDensity densityWeight) *
    ∫⁻ u, betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1) u * g u ∂interval
  have hm : Measurable (betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ densityWeight_measurable hk,
    lintegral_withDensity_eq_lintegral_mul _ densityWeight_measurable hf,
    ← lintegral_prod_mul (g := fun u =>
      betaPDF ((n : ℝ) / 2 + 1) (exponent n + 1) u * g u)
      (densityWeight_measurable.mul hf).aemeasurable
      (hm.mul hg).aemeasurable, extendFlat,
    lintegral_map (densityWeight_measurable.mul hk) extendPoint_measurable,
    lintegral_withDensity_eq_lintegral_mul (σ.prod interval)
      (f := fun p => jac n p.2) ((jac_measurable n).comp measurable_snd)
      (g := fun p => ((densityWeight (n := n + 1)) * k) (extendPoint p))
      ((densityWeight_measurable.mul hk).comp extendPoint_measurable)]
  apply lintegral_congr_ae
  filter_upwards [product_support hw] with p hp
  rcases p with ⟨w,u⟩
  simp only [Pi.mul_apply, ← mul_assoc]
  rw [extendWeight hn hp.1 hp.2, hgf _ _ hp.1 hp.2]
  ac_rfl

end
end GrossCrossings.Directional.WindowDensity
