import GrossCrossings.Directional.ThreeHeightMoment
import GrossCrossings.Directional.ThreeComparison

/-!
# The weighted sum of derivatives for a smoothed cutoff

Bound each term by a truncated moment, then sum before taking the square
root. The space of the lifted derivatives may differ from the space on
which the shape tests live. Derivative estimates and regularity of the
smoothing are hypotheses. No particular kernel is constructed here.
-/

namespace GrossCrossings.Directional.ThreeSobolevSum

open MeasureTheory Real ThreeHeightMoment

noncomputable section

variable {Y ι : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {D h f : Y → ℝ} {A C H B K δ : ℝ} {d : ℕ} {I : Finset ι} {P : ι → Y → ℝ}

/-- A finite sum indexed by the differential monomials of order at most d.
The family includes the order-zero term when used for the Sobolev norm. -/
def sobolev (μ : Measure Y) (h : Y → ℝ) (d : ℕ) (I : Finset ι) (P : ι → Y → ℝ) : ℝ :=
  √(∑ i ∈ I, ∫ y, (h y ^ d * P i y) ^ 2 ∂μ)

/-- A single weighted derivative is square integrable. Its squared norm
is controlled by the height moment on the support. -/
theorem term_le (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ y, 0 ≤ h y) (hb : ∀ y, h y ≤ A * D y)
    (d : ℕ) (hf : Measurable f)
    (hs : ∀ y, 2 * H < D y → f y = 0)
    (hfB : ∀ y, D y ≤ 2 * H → |f y| ≤ B) :
    Integrable (fun y => (h y ^ d * f y) ^ 2) μ ∧
      (∫ y, (h y ^ d * f y) ^ 2 ∂μ) ≤
        B ^ 2 * (∫ y in {y | D y ≤ 2 * H}, h y ^ (2 * d) ∂μ) := by
  let S := {y | D y ≤ 2 * H}
  have hS : MeasurableSet S := measurableSet_le hD measurable_const
  let g := S.indicator (fun y => h y ^ (2 * d))
  have hgi : Integrable g μ :=
    (integrable_indicator_iff hS).mpr (integrable_height hD hh hA hp hb (2 * d) (2 * H))
  have hle (y : Y) : (h y ^ d * f y) ^ 2 ≤ B ^ 2 * g y := by
    by_cases hy : D y ≤ 2 * H
    · have hB : f y ^ 2 ≤ B ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f y)) (hfB y hy) 2
      have hg : g y = h y ^ (2 * d) := Set.indicator_of_mem (show y ∈ S from hy) _
      rw [hg, mul_pow, Nat.mul_comm 2 d, pow_mul, mul_comm (B ^ 2)]
      exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    · simp [g, S, hy, hs y (lt_of_not_ge hy)]
  have hi : Integrable (fun y => (h y ^ d * f y) ^ 2) μ := by
    apply (hgi.const_mul (B ^ 2)).mono' (((hh.pow_const d).mul hf).pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle y
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, B ^ 2 * g y ∂μ := integral_mono hi (hgi.const_mul (B ^ 2)) hle
    _ = _ := by rw [integral_const_mul, integral_indicator hS]

/-- The finite family costs the square root of the number of terms. -/
theorem sobolev_le (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ y, 0 ≤ h y) (hb : ∀ y, h y ≤ A * D y)
    (d : ℕ) (hB : 0 ≤ B) (hP : ∀ i ∈ I, Measurable (P i))
    (hs : ∀ i ∈ I, ∀ y, 2 * H < D y → P i y = 0)
    (hbound : ∀ i ∈ I, ∀ y, D y ≤ 2 * H → |P i y| ≤ B) :
    sobolev μ h d I P ≤
      √(I.card : ℝ) * B * √(∫ y in {y | D y ≤ 2 * H}, h y ^ (2 * d) ∂μ) := by
  unfold sobolev
  have hsum := Finset.sum_le_sum (s := I) (fun i hi =>
    (term_le (μ := μ) hD hh hA hp hb d (hP i hi) (hs i hi) (hbound i hi)).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine (sqrt_le_sqrt hsum).trans ?_
  rw [sqrt_mul (Nat.cast_nonneg _), sqrt_mul (sq_nonneg _), sqrt_sq hB, mul_assoc]

/-- The factor independent of the cutoff and smoothing width. -/
def normConstant (I : Finset ι) (d : ℕ) (A C K : ℝ) : ℝ :=
  √(I.card : ℝ) * K * (4 * A * √(1 + C) / log 2 * (2 * A) ^ (d - 1))

/-- Derivative bounds at scale δ and the upper tail of the cutoff imply
the weighted norm estimate used for the comparison. -/
theorem norm_le (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ y, 0 ≤ h y) (hb : ∀ y, h y ≤ A * D y)
    (hC : 0 ≤ C) (ht : Tail μ D C) (hd : 1 ≤ d) (hH : 2 ≤ H)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hδ : 0 < δ) (hP : ∀ i ∈ I, Measurable (P i))
    (hs : ∀ i ∈ I, ∀ y, 2 * H < D y → P i y = 0)
    (hbound : ∀ i ∈ I, ∀ y, D y ≤ 2 * H → |P i y| ≤ B * K * (δ ^ d)⁻¹) :
    sobolev μ h d I P ≤ B *
      (normConstant I d A C K * (δ ^ d)⁻¹ * H ^ (d - 1) * log (2 * H)) := by
  refine (sobolev_le hD hh hA hp hb d (by positivity) hP hs hbound).trans ?_
  refine (mul_le_mul_of_nonneg_left (moment_le hD hh hA hp hb hC ht hd hH)
    (show 0 ≤ √(I.card : ℝ) * (B * K * (δ ^ d)⁻¹) by positivity)).trans ?_
  unfold normConstant
  exact le_of_eq (by ring)

open ThreeComparison

/-- The derivative hypotheses only concern the smoothed, truncated tests.
The derivatives live on Y and the shape test on X. -/
structure Controlled (I : Finset ι) (D : Y → ℝ) (H B K δ : ℝ) (d : ℕ)
    (P : ι → Y → ℝ) : Prop where
  meas : ∀ i ∈ I, Measurable (P i)
  vanishes : ∀ i ∈ I, ∀ y, 2 * H < D y → P i y = 0
  bound : ∀ i ∈ I, ∀ y, D y ≤ 2 * H → |P i y| ≤ B * K * (δ ^ d)⁻¹

variable {X G : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace G] {ν σ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {kernel : Measure G} [IsProbabilityMeasure kernel] {act : X → G → X}
    {D₀ U V F : X → ℝ}

/-- The comparison with pointwise derivative hypotheses in place of the
Sobolev estimate. The equidistribution estimate remains an input. -/
theorem comparison_of_derivatives
    (κ p cTail cEq : ℝ)
    (admissible : (X → ℝ) → Prop) (deriv : (X → ℝ) → ι → Y → ℝ)
    (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ y, 0 ≤ h y) (hb : ∀ y, h y ≤ A * D y)
    (hC : 0 ≤ C) (ht : Tail μ D C) (hd : 1 ≤ d) (hH : 2 ≤ H)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hc : 0 ≤ cEq) (hp₀ : 0 < p) (hD₀ : Measurable D₀)
    (ha : Measurable (Function.uncurry act))
    (hinv : ∀ᵐ g ∂kernel, MeasurePreserving (fun x => act x g) σ σ)
    (hk : IsCompact {x | D₀ x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ g ∂kernel, D₀ (act x g) ≤ H → D₀ x ≤ 2 * H)
    (hU : Test B U) (hF : Test B F) (hV : Test B V)
    (hsand : ∀ x, ∀ᵐ g ∂kernel, U (act x g) ≤ F x ∧ F x ≤ V (act x g))
    (htail : σ.real {x | H < D₀ x} ≤ log (2 * H) * (cTail / H ^ 2))
    (hderiv : ∀ W : X → ℝ, Test B W →
      admissible (smooth kernel act (cut D₀ H W)) ∧
      Controlled I D H B K δ d (deriv (smooth kernel act (cut D₀ H W))))
    (heq : ∀ f : X → ℝ, HasCompactSupport f → admissible f →
      |(∫ x, f x ∂ν) - (∫ x, f x ∂σ)| ≤ cEq * p ^ (-κ) * sobolev μ h d I (deriv f)) :
    let E := log (2 * H) *
      (cTail / H ^ 2 + cEq * normConstant I d A C K * p ^ (-κ) * (δ ^ d)⁻¹ * H ^ (d - 1))
    (∫ x, U x ∂σ) - B * E ≤ (∫ x, F x ∂ν) ∧
    (∫ x, F x ∂ν) ≤ (∫ x, V x ∂σ) + B * E := by
  refine comparison_of_sobolev d κ δ p cTail (normConstant I d A C K) cEq
    admissible (fun f => sobolev μ h d I (deriv f)) hB hc hp₀ hD₀ ha hinv hk hmove
    hU hF hV hsand htail ?_ heq
  intro W hW
  obtain ⟨hadm, hcW⟩ := hderiv W hW
  exact ⟨hadm, norm_le hD hh hA hp hb hC ht hd hH hB hK hδ hcW.meas hcW.vanishes hcW.bound⟩

end

end GrossCrossings.Directional.ThreeSobolevSum
