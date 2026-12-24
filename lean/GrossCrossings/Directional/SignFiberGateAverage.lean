import GrossCrossings.Directional.SignFiberGateCutSum
import GrossCrossings.Directional.SignFiberGateSplit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging an exact layer over shear

The shear and both translations may depend jointly on length and a random
parameter. Constant shear paths are included as a specialization. No independence
or two-torsion assumption is needed to exchange this average with the
short-length integral. The two-torsion condition enters the row estimates.
-/

namespace GrossCrossings.Directional.SignFiberGateAverage

open Real MeasureTheory Finset SignFiberGrid SignFiberIndependence SignFiberDiskEvent
  SignFiberHaarPair SignFiberTilt SignFiberGateSplit SignFiberGateCutSum
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (N : ι → ℕ) (i : ι)

theorem layer_mem (s β u t₁ t₂ : ℝ) (n k : ℕ) :
    layer N i s β u t₁ t₂ n k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [layer, uniform, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine ⟨by positivity, ?_⟩
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (Nat.cast_nonneg _)).trans (div_self_le_one _)

namespace Process

variable {Ω : Type*} [MeasurableSpace Ω] {β t₁ t₂ : ℝ → Ω → ℝ}

omit [DecidableEq ι] in
private theorem hit_joint (x : ∀ j, Point (N j)) (u : ℝ) (σ : ι → Bool)
    (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂)) :
    MeasurableSet {z : ℝ × Ω | signedHit N x z.1 (β z.1 z.2) u (t₁ z.1 z.2) (t₂ z.1 z.2) σ} := by
  unfold signedHit SignFiberMetric.Hit
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro m
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro l
  have hx := (ht₁.add_const
    (signed σ (fun j ↦ a (x j)))).sub_const (m : ℝ)
  have hy := (ht₂.add_const
    (signed σ (fun j ↦ b (x j)))).sub_const (l : ℝ)
  have h₁ := (measurable_fst.mul (hx.add (hβ.mul hy))).pow_const 2
  have h₂ := (hy.div measurable_fst).pow_const 2
  exact measurableSet_le (h₁.add h₂).sqrt measurable_const

private theorem count_joint (x : ∀ j, Point (N j)) (u : ℝ)
    (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂)) :
    Measurable (fun z : ℝ × Ω => Y N x i z.1 (β z.1 z.2) u (t₁ z.1 z.2) (t₂ z.1 z.2)) := by
  simp only [Y, card_filter]
  apply Finset.measurable_fun_sum
  intro σ _
  exact Measurable.ite (hit_joint N x u σ hβ ht₁ ht₂) measurable_const measurable_const

theorem layer_joint (u : ℝ) (n k : ℕ) (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂)) :
    Measurable (fun z : ℝ × Ω => layer N i z.1 (β z.1 z.2) u (t₁ z.1 z.2) (t₂ z.1 z.2) n k) := by
  unfold layer uniform
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro x _
  apply Measurable.ite _ measurable_const measurable_const
  by_cases h : (pattern (freeSigns (vertical N)) x).card = k
  · simp only [h, true_and]
    exact measurableSet_le measurable_const (count_joint N i x u hβ ht₁ ht₂)
  · simp [h]

private theorem density_integrable (u a b : ℝ) (n k : ℕ)
    (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun z : ℝ × Ω =>
      6*z.1/π * layer N i z.1 (β z.1 z.2) u (t₁ z.1 z.2) (t₂ z.1 z.2) n k)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
  have hd : IntegrableOn (fun s : ℝ => 6*s/π) (Set.Ioc a b) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have hmeas : Measurable (fun z : ℝ × Ω => 6*z.1/π) := by fun_prop
  refine (hd.integrable.comp_fst μ).norm.mono'
    (hmeas.mul (layer_joint N i u n k hβ ht₁ ht₂)).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  have hb := layer_mem N i z.1 (β z.1 z.2) u (t₁ z.1 z.2) (t₂ z.1 z.2) n k
  rw [norm_mul, Real.norm_eq_abs (layer ..), abs_of_nonneg hb.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hb.2

theorem average_integrable (u Z : ℝ) (n k : ℕ)
    (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun w => Icut u Z (fun s => layer N i s (β s w) u (t₁ s w) (t₂ s w) n k)) μ := by
  unfold Icut intervalIntegral
  exact (density_integrable N i u 0 (u*Z) n k hβ ht₁ ht₂ μ).integral_prod_right.sub
    (density_integrable N i u (u*Z) 0 n k hβ ht₁ ht₂ μ).integral_prod_right

/-- The parameter law may have atoms. There is no independence assumption
between the shear and the two shifts. -/
theorem average_swap (u Z : ℝ) (n k : ℕ)
    (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Icut u Z (fun s => ∫ w, layer N i s (β s w) u (t₁ s w) (t₂ s w) n k ∂μ) =
      ∫ w, Icut u Z (fun s => layer N i s (β s w) u (t₁ s w) (t₂ s w) n k) ∂μ := by
  have hs (a b : ℝ) :
      (∫ s in Set.Ioc a b, 6*s/π * ∫ w, layer N i s (β s w) u (t₁ s w) (t₂ s w) n k ∂μ) =
        ∫ w, (∫ s in Set.Ioc a b, 6*s/π * layer N i s (β s w) u (t₁ s w) (t₂ s w) n k) ∂μ := by
    simp_rw [← MeasureTheory.integral_const_mul]
    exact integral_integral_swap (f := fun s w => 6*s/π * layer N i s (β s w) u (t₁ s w) (t₂ s w) n k)
      (density_integrable N i u a b n k hβ ht₁ ht₂ μ)
  unfold Icut intervalIntegral
  rw [hs, hs]
  exact (integral_sub
    (density_integrable N i u 0 (u*Z) n k hβ ht₁ ht₂ μ).integral_prod_right
    (density_integrable N i u (u*Z) 0 n k hβ ht₁ ht₂ μ).integral_prod_right).symm

end Process

variable {t₁ t₂ : ℝ → ℝ}

theorem layer_joint (u : ℝ) (n k : ℕ) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) :
    Measurable (fun z : ℝ × ℝ => layer N i z.1 z.2 u (t₁ z.2) (t₂ z.2) n k) :=
  Process.layer_joint N i u n k (β := fun _ w => w) (t₁ := fun _ w => t₁ w)
    (t₂ := fun _ w => t₂ w) measurable_snd (ht₁.comp measurable_snd) (ht₂.comp measurable_snd)

private theorem slice (s : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : Measurable (fun z : ℝ × ℝ => f z.1 z.2)) : Measurable (f s) := by
  have hp : Measurable (fun β : ℝ => (s, β)) := by fun_prop
  exact hf.comp hp

theorem layer_measurable (s u : ℝ) (n k : ℕ) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) :
    Measurable (fun β => layer N i s β u (t₁ β) (t₂ β) n k) :=
  slice s (fun a β => layer N i a β u (t₁ β) (t₂ β) n k) (layer_joint N i u n k ht₁ ht₂)

theorem average_integrable (u Z : ℝ) (n k : ℕ)
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun β => Icut u Z (fun s => layer N i s β u (t₁ β) (t₂ β) n k)) μ :=
  Process.average_integrable N i u Z n k (β := fun _ w => w) (t₁ := fun _ w => t₁ w)
    (t₂ := fun _ w => t₂ w) measurable_snd (ht₁.comp measurable_snd) (ht₂.comp measurable_snd) μ

/-- The shear law may have atoms. The two shifts are evaluated at the same
shear as the disk test in every layer. -/
theorem average_swap (u Z : ℝ) (n k : ℕ)
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Icut u Z (fun s => ∫ β, layer N i s β u (t₁ β) (t₂ β) n k ∂μ) =
      ∫ β, Icut u Z (fun s => layer N i s β u (t₁ β) (t₂ β) n k) ∂μ :=
  Process.average_swap N i u Z n k (β := fun _ w => w) (t₁ := fun _ w => t₁ w)
    (t₂ := fun _ w => t₂ w) measurable_snd (ht₁.comp measurable_snd) (ht₂.comp measurable_snd) μ

end

end GrossCrossings.Directional.SignFiberGateAverage
