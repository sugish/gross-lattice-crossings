import GrossCrossings.Directional.SignFiberStationary
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The averaging parameter and differentiation of a smoothed test

Only the finite label comparisons have to be measurable for the passage
from the averaging parameter to the translated sample. No measurable
choice of a change of basis is required.
-/

namespace GrossCrossings.Directional.SignFiberConvolution

open MeasureTheory Set Filter Real SignFiberExperiment SignFiberGridMoment
  SignFiberTransfer SignFiberStationary SignFiberSmooth
open scoped Classical Topology ENNReal

noncomputable section

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {μ ν : Measure Ω} {θ σ₀ : Measure G} {m r : ℕ} {C D R : Set Ω}
    {E L U F : Sample Ω m} {S : Set ℝ} {b τ c : ℝ}

private def compareAt (E L U : Sample Ω m) (R C D : Set Ω) (x y : Ω) : Prop :=
  (y ∈ C → x ∈ R ∧ Z E x ≤ Z L y ∧ ∀ σ ∈ labels m, pass L σ y → pass E σ x) ∧
  (x ∈ R → y ∈ D ∧ Z U y ≤ Z E x ∧ ∀ σ ∈ labels m, pass E σ x → pass U σ y)

private theorem measurable_compare (E L U : Sample Ω m) (R : Set Ω)
    (hC : MeasurableSet C) (hD : MeasurableSet D) (x : Ω) :
    MeasurableSet {y | compareAt E L U R C D x y} := by
  apply measurableSet_setOfPred.mpr
  unfold compareAt
  apply Measurable.and
  · refine (measurableSet_setOfPred.mp hC).imp (measurable_const.and
      ((measurableSet_setOfPred.mp (measurableSet_le measurable_const (hz L))).and ?_))
    exact Measurable.forall fun σ => measurable_const.imp
      ((measurableSet_setOfPred.mp (pass_measurable L σ)).imp measurable_const)
  · refine measurable_const.imp ((measurableSet_setOfPred.mp hD).and
      ((measurableSet_setOfPred.mp (measurableSet_le (hz U) measurable_const)).and ?_))
    exact Measurable.forall fun σ => measurable_const.imp
      (measurable_const.imp (measurableSet_setOfPred.mp (pass_measurable U σ)))

variable (A : Family ν θ)

/-- Check distortion directly for almost every averaging parameter.
The singleton hypothesis is sufficient for testing the pointwise
geometric comparison by Dirac measures on the marked-frame space. -/
theorem support_of_action [MeasurableSingletonClass Ω]
    (hR : MeasurableSet R) (hkeep : ∀ x, c ≤ exp τ * E.s x → x ∈ R)
    (hcover : ∀ᵐ x ∂μ, x ∈ R → exp τ * b ≤ E.s x)
    (hd : ∀ᵐ x ∂μ, ∀ᵐ g ∂θ, ∃ f, Distortion E (atPoint F (A.shift g x)) x τ f) :
    Support μ (kernel A) E (scaled E F (-τ)) (scaled E F τ) R (cut F c) (cut F b) := by
  have hc : MeasurableSet (cut F c) := measurableSet_le measurable_const F.ms
  have hb : MeasurableSet (cut F b) := measurableSet_le measurable_const F.ms
  refine ⟨hR, hc, hb, ?_⟩
  filter_upwards [hd, hcover] with x hx hcov
  apply (ae_map_iff (measurable_shift A x).aemeasurable
    (measurable_compare E (scaled E F (-τ)) (scaled E F τ) R hc hb x)).mpr
  filter_upwards [hx] with g hg
  have h := support_of_distortion (μ := Measure.dirac x)
    (κ := fun _ => Measure.dirac (A.shift g x)) (F := F) (b := b) hR hkeep
    (by simpa only [ae_dirac_eq, eventually_pure] using hcov)
    (by simpa only [ae_dirac_eq, eventually_pure] using hg)
  simpa only [compareAt, ae_dirac_eq, eventually_pure] using h.shifts

/-- Translating the input frame by `flow t` can be absorbed by translating
the kernel parameter. Only the latter law has to have a smooth density.
The reference measure σ₀ on parameters can have infinite mass. -/
structure ShiftDensity (A : Family ν θ) (σ₀ : Measure G)
    (flow : ℝ → Ω → Ω) (w : ℝ → G → ℝ) : Prop where
  shifted : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ T : G → G,
    Measurable T ∧ (∀ g x, A.shift g (flow t x) = A.shift (T g) x) ∧
    θ.map T = σ₀.withDensity (fun g => ENNReal.ofReal (w t g))
  measurable : ∀ᶠ t in 𝓝 (0 : ℝ), Measurable (w t)
  nonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᵐ g ∂σ₀, 0 ≤ w t g

variable {flow : ℝ → Ω → Ω} {w w' : ℝ → G → ℝ} {f : Ω → ℝ} {M : ℝ}

/-- The test can be discontinuous. Its dependence on the parameter t
disappears after the change of variables. -/
theorem shifted_integral (h : ShiftDensity A σ₀ flow w) (hf : Measurable f) (x : Ω) :
    (fun t => smooth (kernel A) f (flow t x)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∫ g, w t g * f (A.shift g x) ∂σ₀ := by
  filter_upwards [h.shifted, h.measurable, h.nonneg] with t ht hm hn
  obtain ⟨T, hT, hact, hmap⟩ := ht
  have hg : Measurable (fun g => f (A.shift g x)) := hf.comp (measurable_shift A x)
  have he := integral_map (μ := θ) hT.aemeasurable hg.aestronglyMeasurable
  rw [hmap, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  rw [smooth_eq A hf]
  simp only [hact]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [hn] with g hgn
  rw [ENNReal.toReal_ofReal hgn, smul_eq_mul]

/-- Local assumptions only on the density, independent of any labels,
cutoffs or test functions. -/
structure DensityDerivative (σ₀ : Measure G) (w w' : ℝ → G → ℝ) : Prop where
  base : Integrable (w 0) σ₀
  first : Integrable (w' 0) σ₀
  localBound : ∃ s ∈ 𝓝 (0 : ℝ), ∃ H : G → ℝ, Integrable H σ₀ ∧
    ∀ᵐ g ∂σ₀, ∀ t ∈ s, |w' t g| ≤ H g ∧ HasDerivAt (fun u => w u g) (w' t g) t

private theorem differentiate_density
    (hw : ∀ᶠ t in 𝓝 (0 : ℝ), Measurable (w t)) (hd : DensityDerivative σ₀ w w')
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) (x : Ω) :
    HasDerivAt (fun t => ∫ g, w t g * f (A.shift g x) ∂σ₀)
      (∫ g, w' 0 g * f (A.shift g x) ∂σ₀) 0 := by
  obtain ⟨s, hs, H, hH, ha⟩ := hd.localBound
  have hg : Measurable (fun g => f (A.shift g x)) := hf.comp (measurable_shift A x)
  have hbg : ∀ᵐ g ∂σ₀, ‖f (A.shift g x)‖ ≤ M :=
    ae_of_all _ (fun g => by rw [Real.norm_eq_abs]; exact hb _)
  have hmeas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun g => w t g * f (A.shift g x)) σ₀ :=
    hw.mono fun _ hm => (hm.mul hg).aestronglyMeasurable
  have hbound : ∀ᵐ g ∂σ₀, ∀ t ∈ s, ‖w' t g * f (A.shift g x)‖ ≤ H g * M := by
    filter_upwards [ha] with g hga
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hga t ht).1 (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hga t ht).1)
  have hdiff : ∀ᵐ g ∂σ₀, ∀ t ∈ s, HasDerivAt
      (fun u => w u g * f (A.shift g x)) (w' t g * f (A.shift g x)) t :=
    ha.mono fun g hga t ht => (hga t ht).2.mul_const _
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t g => w t g * f (A.shift g x)) (F' := fun t g => w' t g * f (A.shift g x))
    hs hmeas (hd.base.mul_bdd hg.aestronglyMeasurable hbg)
      (hd.first.mul_bdd hg.aestronglyMeasurable hbg).aestronglyMeasurable
      hbound (hH.mul_const M) hdiff
  exact hder.2

/-- Differentiate the moved kernel. The dominating function is integrable
and is multiplied by the uniform bound on the original test. -/
theorem hasDerivAt_smooth (h : ShiftDensity A σ₀ flow w) (hd : DensityDerivative σ₀ w w')
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) (x : Ω) :
    HasDerivAt (fun t => smooth (kernel A) f (flow t x))
      (∫ g, w' 0 g * f (A.shift g x) ∂σ₀) 0 := by
  exact (differentiate_density A h.measurable hd hf hb x).congr_of_eventuallyEq
    (shifted_integral A h hf x)

/-- An L¹ bound on a signed kernel controls the supremum of its action.
This applies separately to each derivative for which a kernel formula
is known, without a positivity assumption on that derivative. -/
theorem kernel_bound {v : G → ℝ} {K : ℝ}
    (hv : Integrable v σ₀) (hk : (∫ g, |v g| ∂σ₀) ≤ K)
    (hb : ∀ x, |f x| ≤ M) (x : Ω) :
    |∫ g, v g * f (A.shift g x) ∂σ₀| ≤ K * M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hb x)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (hv.abs.mul_const M) ?_) ?_
  · refine ae_of_all _ (fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hk hm

theorem value_bound (E : Sample Ω m) (r : ℕ) (S : Set ℝ) (C : Set Ω) (x : Ω) :
    |C.indicator (value E r S) x| ≤ ((2 : ℝ) ^ m) ^ r := by
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx, abs_of_nonneg (value_nonneg _ _ _ _)]
    refine le_trans (value_le_weight _ _ _ _) ?_
    unfold weight
    exact_mod_cast ((Y E x).descFactorial_le_pow r).trans (Nat.pow_le_pow_left (Y_le E x) r)
  · rw [indicator_of_notMem hx, abs_zero]
    positivity

/-- The order-zero norm uses only the fact that the averaging law is a
probability. -/
theorem smooth_sup [Nonempty Ω] [IsProbabilityMeasure θ]
    (hb : ∀ x, |f x| ≤ M) :
    (⨆ x, |smooth (kernel A) f x|) ≤ M := by
  apply ciSup_le
  intro x
  let : IsProbabilityMeasure (kernel A x) := kernel_probability A x
  have hnorm : ∀ᵐ y ∂kernel A x, ‖f y‖ ≤ M :=
    ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact hb _)
  simpa only [smooth, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hnorm

/-- A uniform derivative bound with the full multiplicity factor. Neither
the bound nor the density hypotheses depend on the height cutoff. -/
theorem derivative_sup [Nonempty Ω] {K : ℝ}
    (h : ShiftDensity A σ₀ flow w) (hd : DensityDerivative σ₀ w w')
    (hk : (∫ g, |w' 0 g| ∂σ₀) ≤ K) (hC : MeasurableSet C) (hS : MeasurableSet S)
    (E : Sample Ω m) (r : ℕ) :
    (⨆ x, |deriv (fun t => smooth (kernel A) (C.indicator (value E r S)) (flow t x)) 0|) ≤
      K * ((2 : ℝ) ^ m) ^ r := by
  have hf : Measurable (C.indicator (value E r S)) :=
    ((weight_measurable (Y_measurable E) r).indicator (hz E hS)).indicator hC
  apply ciSup_le
  intro x
  rw [(hasDerivAt_smooth A h hd hf (value_bound E r S C) x).deriv]
  exact kernel_bound A hd.first hk (value_bound E r S C) x

/-- Combining the height-independent bounds with a supplied first-order
level estimate gives precisely the discrepancy used in the transfer.
Higher-order estimates require the corresponding higher derivatives. -/
theorem first_order_close [Nonempty Ω] [IsProbabilityMeasure θ] {K P : ℝ}
    (h : ShiftDensity A σ₀ flow w) (hd : DensityDerivative σ₀ w w')
    (hk : (∫ g, |w' 0 g| ∂σ₀) ≤ K) (hP : 0 ≤ P)
    (hC : MeasurableSet C) (hS : MeasurableSet S) (E : Sample Ω m) (r : ℕ)
    (hlevel : Close A μ (C.indicator (value E r S))
      (P * ((⨆ x, |smooth (kernel A) (C.indicator (value E r S)) x|) +
        (⨆ x, |deriv (fun t => smooth (kernel A) (C.indicator (value E r S)) (flow t x)) 0|)))) :
    Close A μ (C.indicator (value E r S)) (P * (1 + K) * ((2 : ℝ) ^ m) ^ r) := by
  refine le_trans hlevel ?_
  rw [mul_assoc P, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (smooth_sup A (value_bound E r S C))
      (derivative_sup A h hd hk hC hS E r)) hP

/-- Convolution against a possibly signed weight on the parameter space. -/
def weighted (σ₀ : Measure G) (v : G → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ g, v g * f (A.shift g x) ∂σ₀

/-- This transport law uses invariance of the parameter measure. It also
works for signed kernels and thus can be iterated. -/
structure Move (A : Family ν θ) (σ₀ : Measure G) (v : G → ℝ)
    (flow : ℝ → Ω → Ω) (w : ℝ → G → ℝ) : Prop where
  shifted : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ T : G → G,
    MeasurePreserving T σ₀ σ₀ ∧ (∀ g x, A.shift g (flow t x) = A.shift (T g) x) ∧
    (∀ g, w t (T g) = v g)
  measurable : ∀ᶠ t in 𝓝 (0 : ℝ), Measurable (w t)

variable {u v : G → ℝ}

theorem weighted_step (h : Move A σ₀ v flow w) (hd : DensityDerivative σ₀ w w')
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    (fun x => deriv (fun t => weighted A σ₀ v f (flow t x)) 0) =
      weighted A σ₀ (w' 0) f := by
  funext x
  apply HasDerivAt.deriv
  apply (differentiate_density A h.measurable hd hf hb x).congr_of_eventuallyEq
  filter_upwards [h.shifted, h.measurable] with t ht hm
  obtain ⟨T, hT, hact, hw⟩ := ht
  have hm' : Measurable (fun g => w t g * f (A.shift g x)) :=
    hm.mul (hf.comp (measurable_shift A x))
  have he := integral_map (μ := σ₀) hT.measurable.aemeasurable hm'.aestronglyMeasurable
  rw [hT.map_eq] at he
  simp only [weighted, hact, hw] at he ⊢
  exact he.symm

/-- Apply directional derivatives in list order, including the empty word. -/
def mixed : List (ℝ → Ω → Ω) → (Ω → ℝ) → (Ω → ℝ)
  | [], φ => φ
  | d :: ds, φ => mixed ds (fun x => deriv (fun t => φ (d t x)) 0)

/-- A list of kernel-only data for differentiating in several directions.
There is no derivative or norm assumption on an averaged test here. -/
inductive Chain (A : Family ν θ) (σ₀ : Measure G) :
    (G → ℝ) → List (ℝ → Ω → Ω) → (G → ℝ) → Prop where
  | nil (v : G → ℝ) : Chain A σ₀ v [] v
  | cons {v z : G → ℝ} {w w' : ℝ → G → ℝ}
      {d : ℝ → Ω → Ω} {ds : List (ℝ → Ω → Ω)} :
      Move A σ₀ v d w → DensityDerivative σ₀ w w' →
      Chain A σ₀ (w' 0) ds z → Chain A σ₀ v (d :: ds) z

theorem mixed_weighted {ds : List (ℝ → Ω → Ω)} (hc : Chain A σ₀ u ds v)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    mixed ds (weighted A σ₀ u f) = weighted A σ₀ v f := by
  induction hc with
  | nil => rfl
  | cons hm hd _ ih =>
    rw [mixed, weighted_step A hm hd hf hb]
    exact ih

theorem smooth_weighted (hθ : θ = σ₀.withDensity (fun g => ENNReal.ofReal (u g)))
    (hu : Measurable u) (hn : ∀ᵐ g ∂σ₀, 0 ≤ u g) (hf : Measurable f) :
    smooth (kernel A) f = weighted A σ₀ u f := by
  rw [smooth_eq A hf]
  funext x
  have h : ∀ φ : G → ℝ, (∫ g, φ g ∂θ) = ∫ g, u g * φ g ∂σ₀ := by
    intro φ
    rw [hθ, integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn] with g hg
    rw [ENNReal.toReal_ofReal hg, smul_eq_mul]
  exact h (fun g => f (A.shift g x))

/-- Uniform bound for an arbitrary word of infinitesimal translations. -/
theorem mixed_sup [Nonempty Ω] {ds : List (ℝ → Ω → Ω)} {K : ℝ}
    (hθ : θ = σ₀.withDensity (fun g => ENNReal.ofReal (u g)))
    (hu : Measurable u) (hn : ∀ᵐ g ∂σ₀, 0 ≤ u g)
    (hc : Chain A σ₀ u ds v) (hv : Integrable v σ₀)
    (hk : (∫ g, |v g| ∂σ₀) ≤ K)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    (⨆ x, |mixed ds (smooth (kernel A) f) x|) ≤ K * M := by
  rw [smooth_weighted A hθ hu hn hf, mixed_weighted A hc hf hb]
  exact ciSup_le (kernel_bound A hv hk hb)

/-- A level bound expressed through finitely many actual suprema gives
the smooth-test discrepancy after summing the kernel L¹ budgets. Include
the empty word if the level bound uses the undifferentiated test.
The level bound itself is an arithmetic input. -/
theorem mixed_close [Nonempty Ω] {ι : Type*} (I : Finset ι)
    (ds : ι → List (ℝ → Ω → Ω)) (V : ι → G → ℝ) (K : ι → ℝ) {P : ℝ}
    (hθ : θ = σ₀.withDensity (fun g => ENNReal.ofReal (u g)))
    (hu : Measurable u) (hn : ∀ᵐ g ∂σ₀, 0 ≤ u g) (hP : 0 ≤ P)
    (hc : ∀ i ∈ I, Chain A σ₀ u (ds i) (V i))
    (hv : ∀ i ∈ I, Integrable (V i) σ₀)
    (hk : ∀ i ∈ I, (∫ g, |V i g| ∂σ₀) ≤ K i)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M)
    (hlevel : Close A μ f (P * ∑ i ∈ I, ⨆ x, |mixed (ds i) (smooth (kernel A) f) x|)) :
    Close A μ f (P * (∑ i ∈ I, K i) * M) := by
  refine le_trans hlevel ?_
  rw [mul_assoc P, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hP
  refine Finset.sum_le_sum ?_
  intro i hi
  exact mixed_sup A hθ hu hn (hc i hi) (hv i hi) (hk i hi) hf hb

/-- The multiplicity cost in the moving Gross-plane comparison.
Both the total and shortest-length restricted tests are covered. -/
theorem factorial_close [Nonempty Ω] {ι : Type*} (I : Finset ι)
    (ds : ι → List (ℝ → Ω → Ω)) (V : ι → G → ℝ) (K : ι → ℝ) {P : ℝ}
    (hθ : θ = σ₀.withDensity (fun g => ENNReal.ofReal (u g)))
    (hu : Measurable u) (hn : ∀ᵐ g ∂σ₀, 0 ≤ u g) (hP : 0 ≤ P)
    (hc : ∀ i ∈ I, Chain A σ₀ u (ds i) (V i))
    (hv : ∀ i ∈ I, Integrable (V i) σ₀)
    (hk : ∀ i ∈ I, (∫ g, |V i g| ∂σ₀) ≤ K i)
    (hC : MeasurableSet C) (hS : MeasurableSet S) (E : Sample Ω m) (r : ℕ)
    (hlevel : Close A μ (C.indicator (value E r S)) (P *
      ∑ i ∈ I, ⨆ x, |mixed (ds i) (smooth (kernel A) (C.indicator (value E r S))) x|)) :
    Close A μ (C.indicator (value E r S)) (P * (∑ i ∈ I, K i) * ((2 : ℝ) ^ m) ^ r) :=
  mixed_close A I ds V K hθ hu hn hP hc hv hk
    (((weight_measurable (Y_measurable E) r).indicator (hz E hS)).indicator hC)
    (value_bound E r S C) hlevel

end
end GrossCrossings.Directional.SignFiberConvolution
