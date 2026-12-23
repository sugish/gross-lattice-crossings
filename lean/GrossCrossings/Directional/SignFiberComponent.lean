import GrossCrossings.Directional.SignFiberConvolution

/-!
# Conditioning the smooth comparison on a determinant component

In the notation of `poisson-planes.md` §4, B is the determinant component
E_g and c is its inverse mass c_g. Both measures here are on the full
marked space, before the arithmetic height cutoff. The component is a
separate operation from the subsequent restriction to retained shapes.

The two mass identities and invariance of the component under the real
translations are explicit inputs. The arithmetic count of the component,
its Haar mass, and the underlying full-space level estimate are not proved
here.
-/

namespace GrossCrossings.Directional.SignFiberComponent

open MeasureTheory Set SignFiberExperiment SignFiberTransfer
  SignFiberStationary SignFiberConvolution
open scoped Classical ENNReal

noncomputable section

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {μ ν : Measure Ω} {θ : Measure G} {B C : Set Ω}
    {f : Ω → ℝ} {c e : ℝ} {m : ℕ}

variable (A : Family ν θ)

/-- Almost every averaging parameter fixes the component as a set. -/
def Fixed (B : Set Ω) : Prop := ∀ᵐ g ∂θ, (A.shift g) ⁻¹' B = B

/-- The same translations preserve conditional Haar probability.
No invariance of the arithmetic population is required. -/
def restricted (hB : MeasurableSet B) (h : Fixed A B) : Family (retained ν B) θ where
  shift := A.shift
  joint := A.joint
  preserves := by
    filter_upwards [A.preserves, h] with g hg hfix
    have ht := hg.restrict_preimage hB
    rw [hfix] at ht
    exact ht.smul_measure (ν B)⁻¹

theorem same_kernel (hB : MeasurableSet B) (h : Fixed A B) :
    kernel (restricted A hB h) = kernel A := rfl

/-- The determinant indicator can be inserted before smoothing, even when
the test itself contains discontinuous disk and height cutoffs. -/
theorem commute (hB : MeasurableSet B) (h : Fixed A B) (hf : Measurable f) :
    smooth (kernel A) (B.indicator f) = B.indicator (smooth (kernel A) f) := by
  rw [smooth_eq A (hf.indicator hB), smooth_eq A hf]
  funext x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    apply integral_congr_ae
    filter_upwards [h] with g hg
    have hm : A.shift g x ∈ B := show x ∈ (A.shift g) ⁻¹' B by rwa [hg]
    exact indicator_of_mem hm _
  · rw [indicator_of_notMem hx]
    have he : (∫ g, B.indicator f (A.shift g x) ∂θ) = ∫ _ : G, (0 : ℝ) ∂θ := by
      apply integral_congr_ae
      filter_upwards [h] with g hg
      have hm : A.shift g x ∉ B := show x ∉ (A.shift g) ⁻¹' B by rwa [hg]
      exact indicator_of_notMem hm _
    simpa using he

/-- For a component of mass 1/c, the conditioned integral is c times
the integral of the smoothed component test on the full space. -/
theorem component_integral (hB : MeasurableSet B) (h : Fixed A B) (hf : Measurable f)
    (hm : μ.real B = c⁻¹) :
    (∫ x, smooth (kernel (restricted A hB h)) f x ∂retained μ B) =
      c * ∫ x, smooth (kernel A) (B.indicator f) x ∂μ := by
  rw [same_kernel, retained_integral, commute A hB h hf, integral_indicator hB,
    hm, div_eq_inv_mul, inv_inv]

/-- Equal component masses give one factor c for the discrepancy,
with no second normalization error. -/
theorem discrepancy (hB : MeasurableSet B) (h : Fixed A B) (hf : Measurable f)
    (hc : 0 < c) (hμ : μ.real B = c⁻¹) (hν : ν.real B = c⁻¹) :
    |(∫ x, smooth (kernel (restricted A hB h)) f x ∂retained μ B) -
      ∫ x, smooth (kernel (restricted A hB h)) f x ∂retained ν B| =
      c * |(∫ x, smooth (kernel A) (B.indicator f) x ∂μ) -
        ∫ x, smooth (kernel A) (B.indicator f) x ∂ν| := by
  rw [component_integral A hB h hf hμ, component_integral A hB h hf hν,
    ← mul_sub, abs_mul, abs_of_pos hc]

theorem close (hB : MeasurableSet B) (h : Fixed A B) (hf : Measurable f)
    (hc : 0 < c) (hμ : μ.real B = c⁻¹) (hν : ν.real B = c⁻¹)
    (ht : Close A μ (B.indicator f) e) :
    Close (restricted A hB h) (retained μ B) f (c * e) := by
  unfold Close
  rw [discrepancy A hB h hf hc hμ hν]
  exact mul_le_mul_of_nonneg_left ht hc.le

/-- Both measures are probabilities and the conditional test satisfies
all the integration and invariance requirements of the next transfer. -/
theorem conditional_test [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure θ] {M : ℝ}
    (hB : MeasurableSet B) (h : Fixed A B) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ M) (hc : 0 < c) (hμ : μ.real B = c⁻¹) (hν : ν.real B = c⁻¹)
    (ht : Close A μ (B.indicator f) e) :
    IsProbabilityMeasure (retained μ B) ∧ IsProbabilityMeasure (retained ν B) ∧
      Test (retained μ B) (retained ν B) (kernel A) f (c * e) := by
  let hp : IsProbabilityMeasure (retained μ B) :=
    retained_probability (hμ.symm ▸ inv_pos.mpr hc)
  let hq : IsProbabilityMeasure (retained ν B) :=
    retained_probability (hν.symm ▸ inv_pos.mpr hc)
  exact ⟨hp, hq, test (restricted A hB h) hf hb (close A hB h hf hc hμ hν ht)⟩

/-- The full-space test includes both indicators. Conditioning removes
only B, leaving the auxiliary height cutoff C in the test. -/
theorem factorial_component [Nonempty Ω] {ι : Type*} (I : Finset ι)
    (ds : ι → List (ℝ → Ω → Ω)) (V : ι → G → ℝ) (K : ι → ℝ)
    {σ₀ : Measure G} {u : G → ℝ} {P : ℝ} {S : Set ℝ}
    (hB : MeasurableSet B) (h : Fixed A B)
    (hc : 0 < c) (hμ : μ.real B = c⁻¹) (hν : ν.real B = c⁻¹)
    (hθ : θ = σ₀.withDensity (fun g => ENNReal.ofReal (u g)))
    (hu : Measurable u) (hn : ∀ᵐ g ∂σ₀, 0 ≤ u g) (hP : 0 ≤ P)
    (hchain : ∀ i ∈ I, Chain A σ₀ u (ds i) (V i))
    (hv : ∀ i ∈ I, Integrable (V i) σ₀)
    (hk : ∀ i ∈ I, (∫ g, |V i g| ∂σ₀) ≤ K i)
    (hC : MeasurableSet C) (hS : MeasurableSet S) (E : Sample Ω m) (r : ℕ)
    (hlevel : Close A μ ((B ∩ C).indicator (value E r S)) (P *
      ∑ i ∈ I, ⨆ x, |mixed (ds i) (smooth (kernel A) ((B ∩ C).indicator (value E r S))) x|)) :
    Close (restricted A hB h) (retained μ B) (C.indicator (value E r S))
      (c * (P * (∑ i ∈ I, K i) * ((2 : ℝ) ^ m) ^ r)) := by
  have hf : Measurable (C.indicator (value E r S)) :=
    ((SignFiberGridMoment.weight_measurable (Y_measurable E) r).indicator (hz E hS)).indicator hC
  refine close A hB h hf hc hμ hν ?_
  rw [indicator_indicator]
  exact factorial_close A I ds V K hθ hu hn hP hchain hv hk (hB.inter hC) hS E r hlevel

end
end GrossCrossings.Directional.SignFiberComponent
