import GrossCrossings.Directional.SignFiberAverageRows

/-!
# Mixing conditional estimates over an auxiliary probability space

A common set of error coefficients survives integration. No independence
or finiteness of the mixing space is needed, and only the subsets of I
used by the assembly need measurable row values.
-/

namespace GrossCrossings.Directional.SignFiberRowMix

open MeasureTheory SignFiberAssembly SignFiberAverageRows

noncomputable section

variable {ξ ι : Type*} [MeasurableSpace ξ] {μ : Measure ξ} [IsProbabilityMeasure μ]
  {I : Finset ι} {r d m : ℕ} {G o t δ e : ℝ} {S : ξ → Finset ι → ℝ}

private theorem average_bound {f : ξ → ℝ} {A B : ℝ} (hf : Integrable f μ)
    (h : ∀ z, |f z - A| ≤ B) : |(∫ z, f z ∂μ) - A| ≤ B := by
  have h' : ‖∫ z, f z - A ∂μ‖ ≤ B * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact h z)
  rwa [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
    mul_one, Real.norm_eq_abs] at h'

private theorem average_zero {f : ξ → ℝ} {B : ℝ} (hf : Integrable f μ)
    (h : ∀ z, |f z| ≤ B) : |∫ z, f z ∂μ| ≤ B := by
  simpa only [sub_zero] using
    (average_bound (A := 0) (B := B) hf (fun z ↦ by simpa using h z))

/-- Average the single-fiber values, leaving the two outside terms and
the error coefficients unchanged. -/
theorem mix (hi : ∀ J ∈ I.powerset, Integrable (fun z ↦ S z J) μ)
    (h : ∀ z, Conditional I r d G (data (S z) o t δ e m)) :
    Conditional I r d G (data (fun J ↦ ∫ z, S z J ∂μ) o t δ e m) := by
  refine ⟨by simp only [data]; positivity, by simp only [data]; positivity,
    by simp only [data]; positivity, ?_, ?_, ?_⟩
  · intro J hJ hj hk
    exact average_bound (hi J hJ) (fun z ↦ (h z).middle J hJ hj hk)
  · intro J hJ hj
    exact average_zero (hi J hJ) (fun z ↦ (h z).left J hJ hj)
  · intro J hJ hk
    exact average_zero (hi J hJ) (fun z ↦ (h z).right J hJ hk)

/-- Any common bound on the distance from A gives integrability. -/
theorem integrable_of_bound {f : ξ → ℝ} {A B : ℝ} (hf : Measurable f)
    (h : ∀ z, |f z - A| ≤ B) : Integrable f μ := by
  refine (integrable_const (B + |A|)).mono' hf.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    _ = |f z - A + A| := by rw [sub_add_cancel]
    _ ≤ |f z - A| + |A| := abs_add_le _ _
    _ ≤ _ := add_le_add (h z) le_rfl

private theorem integrable_zero {f : ξ → ℝ} {B : ℝ} (hf : Measurable f)
    (h : ∀ z, |f z| ≤ B) : Integrable f μ :=
  integrable_of_bound (A := 0) (B := B) hf (fun z ↦ by simpa using h z)

/-- The individual conditional estimates already supply the needed
bounds. An independent dominating function is unnecessary. -/
theorem row_integrable (hm : ∀ J ∈ I.powerset, Measurable (fun z ↦ S z J))
    (h : ∀ z, Conditional I r d G (data (S z) o t δ e m))
    (J : Finset ι) (hJ : J ∈ I.powerset) : Integrable (fun z ↦ S z J) μ := by
  let X := data (fun _ : Finset ι ↦ 0) o t δ e m
  by_cases hl : J.card ≤ d
  · exact integrable_zero (B := X.few / M I * w r ^ J.card) (hm J hJ)
      (fun z ↦ (h z).left J hJ hl)
  by_cases hr : I.card - J.card ≤ d
  · exact integrable_zero (B := X.many * w r ^ J.card) (hm J hJ)
      (fun z ↦ (h z).right J hJ hr)
  exact integrable_of_bound (A := G / M I * w r ^ J.card)
    (B := X.central / M I * w r ^ J.card) (hm J hJ)
    (fun z ↦ (h z).middle J hJ (lt_of_not_ge hl) (lt_of_not_ge hr))

/-- Mix over any probability law once the row values are measurable. -/
theorem mix_of_measurable (hm : ∀ J ∈ I.powerset, Measurable (fun z ↦ S z J))
    (h : ∀ z, Conditional I r d G (data (S z) o t δ e m)) :
    Conditional I r d G (data (fun J ↦ ∫ z, S z J ∂μ) o t δ e m) :=
  mix (row_integrable hm h) h

end

end GrossCrossings.Directional.SignFiberRowMix
