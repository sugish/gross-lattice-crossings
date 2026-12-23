import GrossCrossings.Directional.SignFiberExperiment

/-!
# Finite transfer from smoothed tests to the two factorial moments

The measures here are already conditioned on the determinant component.
The arithmetic probability μ is taken *before* the geometric cutoff R.
The Haar probability ν and μ live on a common space of marked frames.
The lower and upper samples use the contracted and expanded disk radii.

A probability kernel models smoothing. Its support conditions compare
individual labels and normalized shortest lengths. We use stationarity
and a smooth-test discrepancy only on specific cutoff functions. No
discrepancy for a discontinuous arithmetic moment is an input. The upper
height cutoff can be taken finite when it covers the smoothing of the
retained arithmetic support. This is the finite-population version of
the exhaustion in §§6–7 of `poisson-fiber-law.md`.

Constructing the marked-frame measures, verifying the geometric support
conditions and proving the analytic bounds on smooth tests remain separate.
-/

namespace GrossCrossings.Directional.SignFiberTransfer

open MeasureTheory Set SignFiberExperiment SignFiberGridMoment
open scoped ENNReal Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m r : ℕ}
    {μ ν : Measure Ω} {κ : Ω → Measure Ω}
    {E L U : Sample Ω m} {R C D : Set Ω} {S : Set ℝ}

/-- The actual signed-label factorial weight with a shortest-length cut.
Use `S = univ` for the full statistic and `S = Iic a` for the restricted one. -/
def value (E : Sample Ω m) (r : ℕ) (S : Set ℝ) : Ω → ℝ :=
  ((Z E) ⁻¹' S).indicator (weight (Y E) r)

theorem value_nonneg (E : Sample Ω m) (r : ℕ) (S : Set ℝ) (x : Ω) :
    0 ≤ value E r S x := by
  by_cases h : x ∈ Z E ⁻¹' S
  · rw [value, indicator_of_mem h]
    exact weight_nonneg _ _ _
  · rw [value, indicator_of_notMem h]

theorem value_le_weight (E : Sample Ω m) (r : ℕ) (S : Set ℝ) (x : Ω) :
    value E r S x ≤ weight (Y E) r x := by
  by_cases h : x ∈ Z E ⁻¹' S
  · rw [value, indicator_of_mem h]
  · rw [value, indicator_of_notMem h]
    exact weight_nonneg _ _ _

theorem value_integrable [IsFiniteMeasure μ] (E : Sample Ω m) (r : ℕ)
    (hS : MeasurableSet S) : Integrable (value E r S) μ :=
  (SignFiberExperiment.weight_integrable E μ r).indicator (hz E hS)

theorem value_univ (E : Sample Ω m) (r : ℕ) :
    value E r univ = weight (Y E) r := by simp [value]

theorem integral_value_Iic (μ : Measure Ω) (E : Sample Ω m) (r : ℕ) (a : ℝ) :
    (∫ x, value E r (Iic a) x ∂μ) = truncated μ (Y E) (Z E) r a :=
  integral_indicator (hz E measurableSet_Iic)

private theorem factorial_mono {a b : ℕ} (h : a ≤ b) (r : ℕ) :
    a.descFactorial r ≤ b.descFactorial r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact Nat.mul_le_mul (Nat.sub_le_sub_right h r) ih

/-- A label inclusion works even when two signed sums coincide. -/
theorem value_mono {x y : Ω} (hS : IsLowerSet S)
    (hZ : Z U y ≤ Z E x)
    (hp : ∀ σ ∈ labels m, pass E σ x → pass U σ y) (r : ℕ) :
    value E r S x ≤ value U r S y := by
  have hcount : Y E x ≤ Y U y := by
    apply Finset.card_le_card
    intro σ hσ
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hs, hp σ hs ht⟩
  by_cases hx : Z E x ∈ S
  · have hy := hS hZ hx
    unfold value weight
    rw [indicator_of_mem (mem_preimage.mpr hx), indicator_of_mem (mem_preimage.mpr hy)]
    exact_mod_cast factorial_mono hcount r
  · rw [value, indicator_of_notMem (show x ∉ Z E ⁻¹' S from hx)]
    exact value_nonneg _ _ _ _

/-- Support conditions for a smoothed contracted test and expanded test.
Only the lower test requires its support inside R. For the upper test
one needs coverage of R, and no estimate of the arithmetic cusp tail. -/
structure Support (μ : Measure Ω) (κ : Ω → Measure Ω) (E L U : Sample Ω m)
    (R C D : Set Ω) : Prop where
  measurableR : MeasurableSet R
  measurableC : MeasurableSet C
  measurableD : MeasurableSet D
  shifts : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x,
    (y ∈ C → x ∈ R ∧ Z E x ≤ Z L y ∧ ∀ σ ∈ labels m, pass L σ y → pass E σ x) ∧
    (x ∈ R → y ∈ D ∧ Z U y ≤ Z E x ∧ ∀ σ ∈ labels m, pass E σ x → pass U σ y)

def smooth (κ : Ω → Measure Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, f y ∂κ x

/-- The inputs are for the smoothed test alone. In particular the
discrepancy is between two integrals of exactly the same function. -/
structure Test (μ ν : Measure Ω) (κ : Ω → Measure Ω) (f : Ω → ℝ) (e : ℝ) : Prop where
  integrable : Integrable (smooth κ f) μ
  haarIntegrable : Integrable (smooth κ f) ν
  invariant : (∫ x, smooth κ f x ∂ν) = ∫ y, f y ∂ν
  discrepancy : |(∫ x, smooth κ f x ∂μ) - ∫ x, smooth κ f x ∂ν| ≤ e

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ x, IsProbabilityMeasure (κ x)]

variable {e : ℝ}

omit [IsProbabilityMeasure ν] in
/-- The contracted statistic, after cutting the Haar cusp and smoothing,
is dominated by the retained arithmetic statistic. -/
theorem lower (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (ht : Test μ ν κ (C.indicator (value L r S)) e) :
    (∫ y in C, value L r S y ∂ν) - e ≤ ∫ x in R, value E r S x ∂μ := by
  have hb := (abs_le.mp ht.discrepancy).1
  rw [ht.invariant, integral_indicator h.measurableC] at hb
  rw [← integral_indicator h.measurableR]
  refine le_trans (by linarith only [hb] :
      _ ≤ ∫ x, smooth κ (C.indicator (value L r S)) x ∂μ) ?_
  refine integral_mono_ae ht.integrable
    ((value_integrable E r hS).indicator h.measurableR) ?_
  filter_upwards [h.shifts] with x hx
  apply le_trans _ (le_of_eq (show (∫ _ : Ω, R.indicator (value E r S) x ∂κ x) =
    R.indicator (value E r S) x by simp))
  refine integral_mono_ae ((value_integrable L r hS).indicator h.measurableC)
    (integrable_const _) ?_
  filter_upwards [hx] with y hy
  by_cases hc : y ∈ C
  · obtain ⟨hr, hz', hp⟩ := hy.1 hc
    simp only [indicator_of_mem hc, indicator_of_mem hr]
    exact value_mono hs hz' hp r
  · simp only [indicator_of_notMem hc]
    by_cases hr : x ∈ R
    · rw [indicator_of_mem hr]
      exact value_nonneg _ _ _ _
    · rw [indicator_of_notMem hr]

/-- No arithmetic tail term occurs on the upper side. -/
theorem upper (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (ht : Test μ ν κ (D.indicator (value U r S)) e) :
    (∫ x in R, value E r S x ∂μ) ≤ (∫ y, value U r S y ∂ν) + e := by
  have hb := (abs_le.mp ht.discrepancy).2
  rw [ht.invariant, integral_indicator h.measurableD] at hb
  have hn : (∫ y in D, value U r S y ∂ν) ≤ ∫ y, value U r S y ∂ν :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (value_nonneg U r S)) (value_integrable U r hS)
  rw [← integral_indicator h.measurableR]
  refine le_trans ?_ (by linarith only [hb, hn] :
      (∫ x, smooth κ (D.indicator (value U r S)) x ∂μ) ≤ _)
  refine integral_mono_ae ((value_integrable E r hS).indicator h.measurableR)
    ht.integrable ?_
  filter_upwards [h.shifts] with x hx
  apply le_trans (le_of_eq (show R.indicator (value E r S) x =
    (∫ _ : Ω, R.indicator (value E r S) x ∂κ x) by simp))
  refine integral_mono_ae (integrable_const _)
    ((value_integrable U r hS).indicator h.measurableD) ?_
  filter_upwards [hx] with y hy
  by_cases hr : x ∈ R
  · obtain ⟨hd, hz', hp⟩ := hy.2 hr
    simp only [indicator_of_mem hr, indicator_of_mem hd]
    exact value_mono hs hz' hp r
  · simp only [indicator_of_notMem hr]
    by_cases hd : y ∈ D
    · rw [indicator_of_mem hd]
      exact value_nonneg _ _ _ _
    · rw [indicator_of_notMem hd]

variable {δ d tail b e₀ : ℝ}

/-- The missing mass is controlled by the *Haar* cutoff and the
discrepancy for the smoothed cutoff alone. The arithmetic mass need
not be estimated independently. -/
theorem mass_lower (h : Support μ κ E L U R C D)
    (ht : Test μ ν κ (C.indicator (fun _ => (1 : ℝ))) e₀)
    (hδ : ν.real Cᶜ + e₀ ≤ δ) : 1 - δ ≤ μ.real R := by
  have hone (W : Sample Ω m) : value W 0 univ = (fun _ => (1 : ℝ)) := by
    rw [value_univ]
    funext
    simp [weight]
  rw [← hone L] at ht
  have hb := lower h MeasurableSet.univ isLowerSet_univ ht
  rw [hone E, hone L, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hb
  rw [measureReal_compl h.measurableC, probReal_univ] at hδ
  linarith only [hb, hδ]

/-- The omitted moment on the lower side can be bounded once for all
shortest-length cutoffs by the omitted full nonnegative moment. -/
theorem pre_normalization (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (hl : Test μ ν κ (C.indicator (value L r S)) e)
    (hu : Test μ ν κ (D.indicator (value U r S)) e)
    (htail : (∫ y in Cᶜ, weight (Y L) r y ∂ν) ≤ tail)
    (hlo : b - d ≤ ∫ y, value L r S y ∂ν)
    (hup : (∫ y, value U r S y ∂ν) ≤ b + d) :
    |(∫ x in R, value E r S x ∂μ) - b| ≤ d + e + tail := by
  have htail' : (∫ y in Cᶜ, value L r S y ∂ν) ≤ tail :=
    le_trans (integral_mono (value_integrable L r hS).integrableOn
      (SignFiberExperiment.weight_integrable L ν r).integrableOn
      (value_le_weight L r S)) htail
  have hsplit := integral_add_compl h.measurableC (value_integrable (μ := ν) L r hS)
  have hpos : 0 ≤ tail := le_trans (integral_nonneg (value_nonneg L r S)) htail'
  apply abs_le.mpr
  constructor
  · linarith only [hlo, htail', hsplit, lower h hS hs hl]
  · linarith only [hup, hpos, upper h hS hs hu]

/-- The probability on the retained population. -/
def retained (μ : Measure Ω) (R : Set Ω) : Measure Ω :=
  (μ R)⁻¹ • μ.restrict R

theorem retained_integral (μ : Measure Ω) (R : Set Ω) (f : Ω → ℝ) :
    (∫ x, f x ∂retained μ R) = (∫ x in R, f x ∂μ) / μ.real R := by
  rw [retained, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def, div_eq_inv_mul]

theorem retained_probability (hR : 0 < μ.real R) :
    IsProbabilityMeasure (retained μ R) := by
  have hne : μ R ≠ 0 := fun h => by simp [measureReal_def, h] at hR
  constructor
  rw [retained, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hne (measure_ne_top μ R)]

/-- The cost of normalization depends on the size of the main term.
Keeping the factor `|b|` matters for diverging scores. -/
theorem normalize {x k e b δ : ℝ} (hk : 1 - δ ≤ k) (hk' : k ≤ 1) (hδ : δ < 1)
    (hx : |x - b| ≤ e) :
    |x / k - b| ≤ (e + δ * |b|) / (1 - δ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  have hkpos := lt_of_lt_of_le hpos hk
  have hnum : |x - b * k| ≤ e + δ * |b| := by
    rw [show x - b * k = x - b + (1 - k) * b by ring]
    refine le_trans (abs_add_le _ _) (add_le_add hx ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hk')]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk]) (abs_nonneg b)
  rw [show x / k - b = (x - b * k) / k by field_simp, abs_div, abs_of_pos hkpos]
  exact le_trans (div_le_div_of_nonneg_right hnum hkpos.le)
    (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hnum) hpos hk)

/-- Only the lower estimate for the contracted Haar statistic and the
upper estimate for the expanded Haar statistic are needed. -/
structure Bracket (μ ν : Measure Ω) (κ : Ω → Measure Ω) (L U : Sample Ω m)
    (C D : Set Ω) (r : ℕ) (S : Set ℝ) (b d e : ℝ) : Prop where
  contracted : Test μ ν κ (C.indicator (value L r S)) e
  expanded : Test μ ν κ (D.indicator (value U r S)) e
  haarLower : b - d ≤ ∫ y, value L r S y ∂ν
  haarUpper : (∫ y, value U r S y ∂ν) ≤ b + d

/-- A single bound for any measurable lower set of normalized shortest lengths. -/
theorem transfer (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (ht : Test μ ν κ (C.indicator (fun _ => (1 : ℝ))) e₀)
    (hδ : ν.real Cᶜ + e₀ ≤ δ) (hsmall : δ < 1)
    (htail : (∫ y in Cᶜ, weight (Y L) r y ∂ν) ≤ tail)
    (hb : Bracket μ ν κ L U C D r S b d e) :
    |(∫ x, value E r S x ∂retained μ R) - b| ≤
      (d + e + tail + δ * |b|) / (1 - δ) := by
  rw [retained_integral]
  exact normalize (mass_lower h ht hδ) measureReal_le_one hsmall
    (pre_normalization h hS hs hb.contracted hb.expanded htail hb.haarLower hb.haarUpper)

/-- Both arithmetic moments on exactly the same retained probability.
Here `d` bounds the one-sided Haar errors including threshold motion,
`e` the smooth-test discrepancy, and `tail` the contracted Haar tail.
The cutoff mass error `δ` is independent of the multiplicity. -/
theorem moments {a B F : ℝ} (h : Support μ κ E L U R C D)
    (ht : Test μ ν κ (C.indicator (fun _ => (1 : ℝ))) e₀)
    (hδ : ν.real Cᶜ + e₀ ≤ δ) (hsmall : δ < 1)
    (htail : (∫ y in Cᶜ, weight (Y L) r y ∂ν) ≤ tail)
    (hb : Bracket μ ν κ L U C D r (Iic a) B d e)
    (hf : Bracket μ ν κ L U C D r univ F d e) :
    IsProbabilityMeasure (retained μ R) ∧
    |truncated (retained μ R) (Y E) (Z E) r a - B| ≤
      (d + e + tail + δ * |B|) / (1 - δ) ∧
    |total (retained μ R) (Y E) r - F| ≤
      (d + e + tail + δ * |F|) / (1 - δ) := by
  have hp := lt_of_lt_of_le (sub_pos.mpr hsmall) (mass_lower h ht hδ)
  have hB := transfer h measurableSet_Iic (isLowerSet_Iic a) ht hδ hsmall htail hb
  have hF := transfer h MeasurableSet.univ isLowerSet_univ ht hδ hsmall htail hf
  rw [integral_value_Iic] at hB
  rw [value_univ] at hF
  exact ⟨retained_probability hp, hB, hF⟩

end
end GrossCrossings.Directional.SignFiberTransfer
