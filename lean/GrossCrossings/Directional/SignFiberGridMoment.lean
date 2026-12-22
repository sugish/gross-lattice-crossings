import GrossCrossings.Directional.SignFiberWeak
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The distribution seen from an ordered tuple of distinct hits

For a count Y the multiplicity is Y.descFactorial r. The original sample
measure is weighted by that multiplicity, then the law of the normalized
shortest length z is obtained by push-forward. The total and truncated
moments used in the CDF comparison are ordinary real integrals.
-/

namespace GrossCrossings.Directional.SignFiberGridMoment

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Number of ordered tuples of distinct hits, as a real weight. -/
def weight (Y : Ω → ℕ) (r : ℕ) (ω : Ω) : ℝ := (Y ω).descFactorial r

def total (μ : Measure Ω) (Y : Ω → ℕ) (r : ℕ) : ℝ :=
  ∫ ω, weight Y r ω ∂μ

def truncated (μ : Measure Ω) (Y : Ω → ℕ) (z : Ω → ℝ) (r : ℕ) (a : ℝ) : ℝ :=
  ∫ ω in z ⁻¹' Iic a, weight Y r ω ∂μ

/-- This normalization weights a sample proportionally to its tuple count. -/
def biased (μ : Measure Ω) (Y : Ω → ℕ) (r : ℕ) : Measure Ω :=
  (ENNReal.ofReal (total μ Y r))⁻¹ • μ.withDensity (fun ω => ENNReal.ofReal (weight Y r ω))

def law (μ : Measure Ω) (Y : Ω → ℕ) (z : Ω → ℝ) (r : ℕ) : Measure ℝ :=
  (biased μ Y r).map z

variable {μ : Measure Ω} {Y : Ω → ℕ} {z : Ω → ℝ} {r : ℕ}

omit [MeasurableSpace Ω] in
theorem weight_nonneg (Y : Ω → ℕ) (r : ℕ) (ω : Ω) : 0 ≤ weight Y r ω :=
  Nat.cast_nonneg _

theorem weight_measurable (hY : Measurable Y) (r : ℕ) : Measurable (weight Y r) :=
  (measurable_of_countable (fun y : ℕ => (y.descFactorial r : ℝ))).comp hY

/-- In a finite experiment the deterministic number of labels bounds Y. -/
theorem weight_integrable [IsFiniteMeasure μ] (hY : Measurable Y)
    {M : ℕ} (hb : ∀ᵐ ω ∂μ, Y ω ≤ M) (r : ℕ) : Integrable (weight Y r) μ := by
  refine (integrable_const ((M : ℝ) ^ r)).mono'
    (weight_measurable hY r).aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg Y r ω)]
  unfold weight
  exact_mod_cast ((Y ω).descFactorial_le_pow r).trans (Nat.pow_le_pow_left hω r)

/-- Event mass before mapping to the length variable. -/
theorem biased_apply (hI : Integrable (weight Y r) μ) (htot : 0 < total μ Y r)
    {s : Set Ω} (hs : MeasurableSet s) :
    biased μ Y r s = ENNReal.ofReal ((∫ ω in s, weight Y r ω ∂μ) / total μ Y r) := by
  rw [biased, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ENNReal.ofReal_div_of_pos htot,
    ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ (weight_nonneg Y r)),
    ENNReal.div_eq_inv_mul]

theorem biased_probability (hI : Integrable (weight Y r) μ) (htot : 0 < total μ Y r) :
    IsProbabilityMeasure (biased μ Y r) := by
  constructor
  rw [biased_apply hI htot MeasurableSet.univ, Measure.restrict_univ]
  change ENNReal.ofReal (total μ Y r / total μ Y r) = 1
  rw [div_self htot.ne', ENNReal.ofReal_one]

theorem law_probability (hI : Integrable (weight Y r) μ) (htot : 0 < total μ Y r)
    (hz : Measurable z) : IsProbabilityMeasure (law μ Y z r) := by
  let h := biased_probability hI htot
  exact Measure.isProbabilityMeasure_map hz.aemeasurable

theorem law_nonneg (Y : Ω → ℕ) (r : ℕ) (hz : Measurable z) (hz₀ : ∀ᵐ ω ∂μ, 0 ≤ z ω) :
    ∀ᵐ x ∂law μ Y z r, 0 ≤ x := by
  unfold law
  rw [ae_map_iff hz.aemeasurable (show MeasurableSet {x : ℝ | 0 ≤ x} from measurableSet_Ici)]
  rw [ae_iff] at hz₀ ⊢
  rw [biased, Measure.smul_apply, withDensity_absolutelyContinuous _ _ hz₀, smul_zero]

/-- The CDF is the ratio of the truncated to the full falling-factorial moment. -/
theorem law_Iic (hI : Integrable (weight Y r) μ) (htot : 0 < total μ Y r)
    (hz : Measurable z) (a : ℝ) :
    (law μ Y z r).real (Iic a) = truncated μ Y z r a / total μ Y r := by
  rw [measureReal_def, law, Measure.map_apply hz measurableSet_Iic,
    biased_apply hI htot (hz measurableSet_Iic), ENNReal.toReal_ofReal]
  · rfl
  · exact div_nonneg (integral_nonneg (weight_nonneg Y r)) htot.le

/-- Integration against the biased length law is a weighted average on the
original space. This statement uses the actual number of ordered tuples. -/
theorem integral_law (hY : Measurable Y) (hz : Measurable z) (htot : 0 < total μ Y r)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f t ∂law μ Y z r) =
      (∫ ω, ((Y ω).descFactorial r : ℝ) * f (z ω) ∂μ) / total μ Y r := by
  rw [law, integral_map hz.aemeasurable hf.aestronglyMeasurable,
    biased, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal htot.le,
    integral_withDensity_eq_integral_toReal_smul (weight_measurable hY r).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_nonneg Y r ω), smul_eq_mul]
  rfl

section Sequence

open SignFiberWeak SignFiberShape SignFiberProfile Topology

variable {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {ν : (n : ℕ) → Measure (Ω' n)} {X : (n : ℕ) → Ω' n → ℕ}
    {Z : (n : ℕ) → Ω' n → ℝ} {R : ℕ → ℕ} {T : ℕ → ℝ}

/-- The two analytic estimates are imposed directly on integrals of the
falling factorial. The underlying experiments may vary with n. -/
def MomentEstimates (ν : (n : ℕ) → Measure (Ω' n)) (X : (n : ℕ) → Ω' n → ℕ)
    (Z : (n : ℕ) → Ω' n → ℝ) (R : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ ε : ℕ → ℝ, Estimates a R T
    (fun n => truncated (ν n) (X n) (Z n) (R n) a)
    (fun n => total (ν n) (X n) (R n)) ε

theorem moment_input
    (hI : ∀ n, Integrable (weight (X n) (R n)) (ν n))
    (htot : ∀ n, 0 < total (ν n) (X n) (R n))
    (hz : ∀ n, Measurable (Z n)) (h : MomentEstimates ν X Z R T) :
    MomentInput (fun n => law (ν n) (X n) (Z n) (R n)) R T := by
  intro a ha
  obtain ⟨ε, hε⟩ := h a ha
  exact ⟨_, _, ε, hε, Eventually.of_forall fun n => law_Iic (hI n) (htot n) (hz n) a⟩

/-- Finite-score weak limit under the two paper estimates. -/
theorem finite_limit
    (hI : ∀ n, Integrable (weight (X n) (R n)) (ν n))
    (htot : ∀ n, 0 < total (ν n) (X n) (R n))
    (hz : ∀ n, Measurable (Z n)) (hz₀ : ∀ n, ∀ᵐ ω ∂ν n, 0 ≤ Z n ω)
    (h : MomentEstimates ν X Z R T) {τ : ℝ} (ht : Tendsto T atTop (𝓝 τ))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, f x ∂law (ν n) (X n) (Z n) (R n)) atTop
      (𝓝 ((1 - A * τ / (1 + A * τ)) * b +
        A * τ / (1 + A * τ) * ∫ z in (0 : ℝ)..2, f z * density z)) := by
  let i : ∀ n, IsProbabilityMeasure (law (ν n) (X n) (Z n) (R n)) :=
    fun n => law_probability (hI n) (htot n) (hz n)
  exact finite_score (fun n => law_nonneg (X n) (R n) (hz n) (hz₀ n))
    (moment_input hI htot hz h) ht hf hb

/-- Infinite-score weak limit under the same paper estimates. -/
theorem infinite_limit
    (hI : ∀ n, Integrable (weight (X n) (R n)) (ν n))
    (htot : ∀ n, 0 < total (ν n) (X n) (R n))
    (hz : ∀ n, Measurable (Z n)) (hz₀ : ∀ n, ∀ᵐ ω ∂ν n, 0 ≤ Z n ω)
    (h : MomentEstimates ν X Z R T) (ht : Tendsto T atTop atTop)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, f x ∂law (ν n) (X n) (Z n) (R n)) atTop
      (𝓝 (∫ z in (0 : ℝ)..2, f z * density z)) := by
  let i : ∀ n, IsProbabilityMeasure (law (ν n) (X n) (Z n) (R n)) :=
    fun n => law_probability (hI n) (htot n) (hz n)
  exact infinite_score (fun n => law_nonneg (X n) (R n) (hz n) (hz₀ n))
    (moment_input hI htot hz h) ht hf hb

end Sequence

end
end GrossCrossings.Directional.SignFiberGridMoment
