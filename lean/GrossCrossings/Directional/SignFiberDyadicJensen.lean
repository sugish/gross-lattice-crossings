import GrossCrossings.Directional.SignFiberDyadicTilt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Transferring block mass back from a second exponential tilt

The count law at w' = exp(t) w has a likelihood ratio with a single
normalizing constant. The tangent inequality for exp at the original
mean bounds this constant from below. This works for both signs of t,
without an estimate of any individual probability by a Gaussian.
-/

namespace GrossCrossings.Directional.SignFiberDyadicJensen

open Finset Real SignFiberTilt SignFiberDyadicTilt
noncomputable section

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {N a : ι → ℝ}
  {w t C D σ : ℝ} {j : ℕ}

theorem q_nonneg (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (j : ℕ) :
    0 ≤ q I N w j :=
  law_nonneg (fun i hi => prob_bounds (hN i hi) hw) j

/-- An exact identity, including count values outside the support. -/
theorem retilt (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (t : ℝ) (j : ℕ) :
    factor I N (exp t * w) * q I N (exp t * w) j =
      factor I N w * (q I N w j * exp ((j : ℝ) * t)) := by
  rw [← tilt hN (mul_pos (exp_pos t) hw), ← mul_assoc, ← tilt hN hw, mul_pow, exp_nat_mul]
  ring

/-- The normalizer ratio is the moment generating function of the count. -/
theorem normalizer_eq (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (t : ℝ) :
    factor I N (exp t * w) / factor I N w =
      ∑ j ∈ range (I.card + 1), q I N w j * exp ((j : ℝ) * t) := by
  apply (div_eq_iff (factor_pos hN hw).ne').mpr
  rw [mul_comm _ (factor I N w), mul_sum]
  simp_rw [← retilt hN hw t]
  rw [← mul_sum, q, law_total, mul_one]

/-- Jensen's inequality here needs only the tangent at the mean. The total
and first moment follow from the push-forward of the Bernoulli atoms. -/
theorem jensen (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) (t : ℝ) :
    exp ((∑ i ∈ I, a i) * t) ≤
      ∑ j ∈ range (I.card + 1), law I a j * exp ((j : ℝ) * t) := by
  let A := ∑ i ∈ I, a i
  calc
    _ = ∑ j ∈ range (I.card + 1),
        (law I a j * (j : ℝ) * (exp (A * t) * t) +
          law I a j * (exp (A * t) * (1 - A * t))) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, law_total, law_mean]
      unfold A
      ring
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      calc
        _ = law I a j * (exp (A * t) * (((j : ℝ) - A) * t + 1)) := by ring
        _ ≤ law I a j * (exp (A * t) * exp (((j : ℝ) - A) * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_one_le_exp _) (exp_pos _).le) (law_nonneg ha j)
        _ = _ := by rw [← exp_add, show A*t + ((j : ℝ) - A)*t = j*t by ring]

omit [DecidableEq ι] in
theorem normalizer_lower (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (t : ℝ) :
    exp ((∑ i ∈ I, prob N w i) * t) ≤ factor I N (exp t * w) / factor I N w := by
  classical
  rw [normalizer_eq hN hw]
  exact jensen (fun i hi => prob_bounds (hN i hi) hw) t

/-- The pointwise comparison retains the signed displacement from the original mean. -/
theorem pointwise (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (t : ℝ) (j : ℕ) :
    exp (-(((j : ℝ) - ∑ i ∈ I, prob N w i) * t)) * q I N (exp t * w) j ≤
      q I N w j := by
  let A := ∑ i ∈ I, prob N w i
  apply (mul_le_mul_iff_right₀ (exp_pos ((j : ℝ) * t))).mp
  calc
    _ = exp (A * t) * q I N (exp t * w) j := by
      rw [← mul_assoc, ← exp_add]
      unfold A
      congr 2
      ring
    _ ≤ factor I N (exp t * w) / factor I N w * q I N (exp t * w) j :=
      mul_le_mul_of_nonneg_right (normalizer_lower hN hw t)
        (q_nonneg hN (mul_pos (exp_pos t) hw) j)
    _ = _ := by
      rw [div_mul_eq_mul_div, retilt hN hw t, mul_div_cancel_left₀ _ (factor_pos hN hw).ne',
        mul_comm]

/-- Any scale σ works. No variance or concentration assumption is required. -/
theorem window (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w)
    (hC : 0 ≤ C) (hσ : 0 < σ) (ht : |t| ≤ D / σ)
    (hj : |(j : ℝ) - ∑ i ∈ I, prob N w i| ≤ C * σ) :
    exp (-(C * D)) * q I N (exp t * w) j ≤ q I N w j := by
  have h : ((j : ℝ) - ∑ i ∈ I, prob N w i) * t ≤ C * D := by
    calc
      _ ≤ |((j : ℝ) - ∑ i ∈ I, prob N w i) * t| := le_abs_self _
      _ ≤ C * σ * (D / σ) := by
        rw [abs_mul]
        exact mul_le_mul hj ht (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg h))
    (q_nonneg hN (mul_pos (exp_pos t) hw) j)) (pointwise hN hw t j)

/-- Transfer any lower bound on a finite block from either retilted law. -/
theorem block (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w)
    (hC : 0 ≤ C) (hσ : 0 < σ) (ht : |t| ≤ D / σ)
    {B : Finset ℕ} (hB : ∀ j ∈ B, |(j : ℝ) - ∑ i ∈ I, prob N w i| ≤ C * σ)
    {p : ℝ} (hp : p ≤ ∑ j ∈ B, q I N (exp t * w) j) :
    exp (-(C * D)) * p ≤ ∑ j ∈ B, q I N w j := by
  apply le_trans (mul_le_mul_of_nonneg_left hp (exp_pos (-(C * D))).le)
  rw [mul_sum]
  exact sum_le_sum fun j hj => window hN hw hC hσ ht (hB j hj)

/-- The two prescribed tilts at the standard deviation of the original law. -/
theorem variance_window (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hV : 0 < ∑ i ∈ I, prob N w i * (1 - prob N w i)) :
    let s := √(∑ i ∈ I, prob N w i * (1 - prob N w i))
    ∀ t : ℝ, t = D / s ∨ t = -(D / s) →
      |(j : ℝ) - ∑ i ∈ I, prob N w i| ≤ C * s →
        exp (-(C * D)) * q I N (exp t * w) j ≤ q I N w j := by
  intro s t ht hj
  have hs : 0 < s := sqrt_pos.mpr hV
  apply window hN hw hC hs _ hj
  rcases ht with rfl | rfl
  · rw [abs_of_nonneg (by positivity : 0 ≤ D / s)]
  · rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ D / s)]

end
end GrossCrossings.Directional.SignFiberDyadicJensen
