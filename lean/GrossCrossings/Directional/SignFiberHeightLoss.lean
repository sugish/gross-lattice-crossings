import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a polynomial support loss in a probability comparison

Section 2 of `level-review-v09.md`. Only the reference probability needs
a tail estimate. A cutoff comparison transfers the tail to the second
probability. A comparison for the cutoff times the test then gives a
uniform bound, with the exponent divided by 1 + b.

The construction of the geometric cutoffs and the two compact-support
estimates are inputs. The test can take values in a real normed space,
including the complex numbers.
-/

namespace GrossCrossings.Directional.SignFiberHeightLoss

open MeasureTheory

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
variable {f : Ω → V} {u : Ω → ℝ} {K C D E b : ℝ}

private theorem cutoff_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hu : Measurable u) (hr : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable u μ := by
  refine (integrable_const (1 : ℝ)).mono' hu.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]
  exact (hr x).2

/-- A comparison on the cutoff and a reference tail bound suffice.
Normalization of *both* measures is used here. -/
theorem transfer_tail (hu : Measurable u) (hr : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (ht : (∫ x, 1 - u x ∂μ) ≤ K)
    (hc : |(∫ x, u x ∂ν) - ∫ x, u x ∂μ| ≤ C) :
    (∫ x, 1 - u x ∂ν) ≤ K + C := by
  rw [integral_sub (integrable_const _) (cutoff_integrable μ hu hr), integral_const,
    probReal_univ, one_smul] at ht
  rw [integral_sub (integrable_const _) (cutoff_integrable ν hu hr), integral_const,
    probReal_univ, one_smul]
  linarith only [ht, (abs_le.mp hc).1]

private theorem discard (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : StronglyMeasurable f) (hd : ∀ x, ‖f x‖ ≤ D)
    (hu : Measurable u) (hr : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    dist (∫ x, f x ∂μ) (∫ x, u x • f x ∂μ) ≤ (∫ x, 1 - u x ∂μ) * D := by
  have h₁ : Integrable f μ :=
    (integrable_const D).mono' hf.aestronglyMeasurable (ae_of_all _ hd)
  have h₂ : Integrable (fun x ↦ u x • f x) μ := by
    refine (integrable_const D).mono' (hu.stronglyMeasurable.smul hf).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hr x).2).trans (hd x)
  rw [dist_eq_norm, ← integral_sub h₁ h₂, ← integral_mul_const]
  have hi : Integrable (fun x ↦ 1 - u x) μ :=
    (integrable_const _).sub (cutoff_integrable μ hu hr)
  refine norm_integral_le_of_norm_le (hi.mul_const D) (ae_of_all _ fun x ↦ ?_)
  have hx := sub_nonneg.mpr (hr x).2
  rw [show f x - u x • f x = (1 - u x) • f x by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left (hd x) hx

/-- A one-height estimate. The same error bound C is used for the
cutoff itself and, after multiplication by D, for the truncated test. -/
theorem compare_at_cutoff (hf : StronglyMeasurable f) (hd : ∀ x, ‖f x‖ ≤ D)
    (hD : 0 ≤ D) (hu : Measurable u) (hr : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (ht : (∫ x, 1 - u x ∂μ) ≤ K)
    (hc : |(∫ x, u x ∂ν) - ∫ x, u x ∂μ| ≤ C)
    (hp : ‖(∫ x, u x • f x ∂ν) - ∫ x, u x • f x ∂μ‖ ≤ C * D) :
    ‖(∫ x, f x ∂ν) - ∫ x, f x ∂μ‖ ≤ 2 * (K + C) * D := by
  have hl := (discard ν hf hd hu hr).trans
    (mul_le_mul_of_nonneg_right (transfer_tail hu hr ht hc) hD)
  have hr' := (discard μ hf hd hu hr).trans (mul_le_mul_of_nonneg_right ht hD)
  rw [← dist_eq_norm] at hp ⊢
  rw [dist_comm] at hr'
  exact (dist_triangle _ _ _).trans ((add_le_add hl
    ((dist_triangle _ _ _).trans (add_le_add hp hr'))).trans (by ring_nf; exact le_rfl))

/-- At the balancing height both sources of error have scale E^(1/(1+b)). -/
theorem balance (hE : 0 < E) (hb : 0 ≤ b) :
    E * ((E ^ (1 / (1 + b)))⁻¹) ^ b = E ^ (1 / (1 + b)) := by
  let t := E ^ (1 / (1 + b))
  have ht : 0 < t := Real.rpow_pos_of_pos hE _
  have hid : t ^ (1 + b) = E := by
    unfold t
    rw [← Real.rpow_mul hE.le, one_div_mul_cancel (by positivity : 1 + b ≠ 0),
      Real.rpow_one]
  calc
    E * t⁻¹ ^ b = t ^ (1 + b) * t⁻¹ ^ b := congrArg (fun x ↦ x * t⁻¹ ^ b) hid.symm
    _ = t := by
      rw [Real.rpow_add ht, Real.rpow_one, Real.inv_rpow ht.le, mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos ht b).ne', mul_one]

/-- For each H ≥ 4, take a cutoff with reference tail K/H and the two
compact-test bounds at cost C E H^b. No upper bound on E is needed. -/
theorem uniform_of_height_loss (hf : StronglyMeasurable f) (hd : ∀ x, ‖f x‖ ≤ D)
    (hD : 0 ≤ D) (hE : 0 < E) (hb : 0 ≤ b)
    (hc : ∀ H : ℝ, 4 ≤ H → ∃ u : Ω → ℝ, Measurable u ∧
      (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧ (∫ x, 1 - u x ∂μ) ≤ K / H ∧
      |(∫ x, u x ∂ν) - ∫ x, u x ∂μ| ≤ C * (E * H ^ b) ∧
      ‖(∫ x, u x • f x ∂ν) - ∫ x, u x • f x ∂μ‖ ≤ C * (E * H ^ b) * D) :
    ‖(∫ x, f x ∂ν) - ∫ x, f x ∂μ‖ ≤
      2 * max 4 (K + C) * E ^ (1 / (1 + b)) * D := by
  let t := E ^ (1 / (1 + b))
  have ht : 0 < t := Real.rpow_pos_of_pos hE _
  by_cases h : 4 ≤ t⁻¹
  · obtain ⟨u, hu, hr, htail, hcut, hprod⟩ := hc t⁻¹ h
    have hsub := compare_at_cutoff hf hd hD hu hr htail hcut hprod
    have heq : E * t⁻¹ ^ b = t := balance hE hb
    rw [heq, div_inv_eq_mul, ← add_mul, ← mul_assoc] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) ht.le) hD)
  · have triv (ρ : Measure Ω) [IsProbabilityMeasure ρ] : ‖∫ x, f x ∂ρ‖ ≤ D := by
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := ρ) (ae_of_all _ hd))
    have hlarge : 1 ≤ 4 * t := (inv_le_iff_one_le_mul₀ ht).mp (not_le.mp h).le
    have hmax := hlarge.trans
      (mul_le_mul_of_nonneg_right (le_max_left 4 (K + C)) ht.le)
    apply (norm_sub_le_of_le (triv ν) (triv μ)).trans
    rw [← two_mul, mul_assoc (2 : ℝ) (max _ _) t]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hmax) hD

end

end GrossCrossings.Directional.SignFiberHeightLoss
