import GrossCrossings.Directional.WindowAngleJacobian
import GrossCrossings.Directional.WindowAngleLimit

/-! # Change of all partial correlations at once

A test may couple every pair of columns. The determinant constraint on
the product of squared residual lengths becomes the quadratic energy
constraint in the fixed coordinates.
-/

namespace GrossCrossings.Directional.WindowAngle

open Real MeasureTheory Set ContinuousLinearMap

noncomputable section

variable {n : ℕ} {h : ℝ}

def correlations (h : ℝ) (w : Pair n → ℝ) : Pair n → ℝ :=
  fun p => partialCos h (w p)

def angularDensity (a : Pair n → ℝ) : ℝ :=
  ∏ p, (1 - a p ^ 2) ^ (-(row p + 2) / 2)

def angularCube (n : ℕ) : Set (Pair n → ℝ) :=
  {a | ∀ p, a p ∈ Ioo (-1) 1}

def multiplier (h w : ℝ) := √(2*h) * exp (-(2 * (h*w^2))) / psi (h*w^2)

def differential (h : ℝ) (w : Pair n → ℝ) :
    (Pair n → ℝ) →L[ℝ] (Pair n → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    (toSpanSingleton ℝ (multiplier h (w p))).comp (proj p)

private theorem dg (hh : 0 < h) (w : Pair n → ℝ) :
    HasFDerivAt (correlations h) (differential h w) w := by
  rw [differential]
  exact hasFDerivAt_pi.mpr fun p => HasFDerivAt.comp _
    (partialCos_deriv hh (w p)).hasFDerivAt (hasFDerivAt_apply p w)

private theorem abs_det (hh : 0 < h) (w : Pair n → ℝ) :
    |(differential h w).det| = ∏ p, multiplier h (w p) := by
  simp only [differential, det_pi, det_toSpanSingleton]
  exact abs_of_nonneg (Finset.prod_nonneg fun p _ =>
    (div_pos (show 0 < √(2*h) * exp (-(2 * (h*w p^2))) by positivity)
      (psi_pos (by positivity))).le)

theorem correlation_range (n : ℕ) (hh : 0 < h) :
    range (correlations (n := n) h) = angularCube n := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩ p
    rw [← partialCos_range hh]
    exact ⟨w p, rfl⟩
  · intro ha
    have he (p : Pair n) : ∃ w, partialCos h w = a p := by
      change a p ∈ range (partialCos h)
      rw [partialCos_range hh]
      exact ha p
    choose w hw using he
    exact ⟨w, funext hw⟩

theorem residual_product (hh : 0 ≤ h) (w : Pair n → ℝ) :
    ∏ p, (1 - correlations h w p ^ 2) = exp (-(2*h) * ∑ p, w p ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [correlations, partialCos_sq hh, sub_sub_cancel]
  congr 1
  ring

/-- The coordinates eliminated by the determinant-one constraint have
the same sign before and after reparametrizing the entire angular cube. -/
theorem eliminated (hh : 0 < h) (u : Input n) :
    1 - (∑ i, u.1 i) + Real.log (∏ p, (1 - correlations h u.2 p ^ 2)) / (2*h)
      = 1 - energy u := by
  rw [residual_product hh.le, Real.log_exp, energy]
  field_simp
  ring

private theorem scalar (hh : 0 < h) (w r : ℝ) :
    multiplier h w * (1 - partialCos h w ^ 2) ^ (-(r + 2) / 2) =
      √(2*h) * factor r (h*w^2) := by
  rw [partialCos_sq hh.le, sub_sub_cancel, Real.rpow_def_of_pos (exp_pos _),
    log_exp, factor, multiplier]
  rw [show r * (h * w ^ 2) =
      -(2 * (h*w^2)) + -(2 * (h*w^2)) * (-(r+2)/2) by ring, exp_add]
  ring

theorem determinant_density (hh : 0 < h) (w : Pair n → ℝ) :
    |(differential h w).det| * angularDensity (correlations h w) =
      √(2*h) ^ Fintype.card (Pair n) * weight h w := by
  rw [abs_det hh, angularDensity, weight, ← Finset.prod_mul_distrib]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => scalar hh (w p) (row p)

/-- Multivariate substitution, with an arbitrary coupled real test.
As usual for Bochner integrals the formula also holds with both sides
zero when the corresponding integrands are not integrable. -/
theorem correlations_integral (hh : 0 < h) (f : (Pair n → ℝ) → ℝ) :
    (∫ a in angularCube n, angularDensity a * f a) =
      √(2*h) ^ Fintype.card (Pair n) * ∫ w, weight h w * f (correlations h w) := by
  have hi : InjOn (correlations (n := n) h) univ :=
    fun _ _ _ _ he => funext fun p =>
      (partialCos_strict hh).injective (congrFun he p)
  have hv := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun w _ => (dg hh w).hasFDerivWithinAt) hi (fun a => angularDensity a * f a)
  rw [image_univ, correlation_range n hh, setIntegral_univ] at hv
  rw [hv, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, determinant_density hh, mul_assoc]

/-- Insert the remaining log length and keep only bases inside the
ball. There is no smoothness or product restriction on the test. -/
theorem slice_integral (hh : 0 < h) (x : Fin (n-1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (f : ℝ → (Pair n → ℝ) → ℝ) :
    let last := fun a : Pair n → ℝ =>
      1 - (∑ i, x i) + Real.log (∏ p, (1 - a p ^ 2)) / (2*h)
    (∫ a in angularCube n, angularDensity a * (if 0 ≤ last a then f (last a) a else 0)) =
      √(2*h) ^ Fintype.card (Pair n) * ∫ w, weight h w *
        (if energy (n := n) (x, w) ≤ 1 then
          f (1 - energy (n := n) (x, w)) (correlations h w) else 0)
    ∧ ∀ w, (x, w) ∈ domain n ↔ 0 ≤ last (correlations h w) := by
  dsimp only
  constructor
  · rw [correlations_integral hh]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have he := eliminated hh (n := n) (x, w)
    dsimp only at he ⊢
    simp only [he, sub_nonneg]
  · intro w
    have he := eliminated hh (n := n) (x, w)
    dsimp only at he
    rw [he, sub_nonneg]
    exact ⟨fun hu => hu.2, fun hu => ⟨hx, hu⟩⟩

end

end GrossCrossings.Directional.WindowAngle
