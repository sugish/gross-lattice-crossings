import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# Recovering the total mass from an unfolded first moment

No finiteness of the ambient measure is assumed. Fatou applied to
normalized counts first bounds the total mass. Only then does a single
count at scale two plus a constant supply an integrable majorant.
This separates the limiting argument from the lattice unfolding.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace GrossCrossings.Directional.HaarMeanLimit

/-- If the nonnegative counts have the stated unfolded mean, pointwise
asymptotic and residue-class bound, their common leading coefficient
determines the total mass. -/
theorem mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → α → ℝ) (n : ℕ) (C κ : ℝ) (hκ : 0 < κ)
    (hF : ∀ m, Measurable (F m)) (hnn : ∀ m x, 0 ≤ F m x)
    (hint : ∀ m : ℕ, 1 ≤ m →
      (∫⁻ x, ENNReal.ofReal (F m x) ∂μ) = ENNReal.ofReal (C * (m : ℝ) ^ n))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun m : ℕ => F m x / (m : ℝ) ^ n) atTop (𝓝 κ))
    (hbound : ∀ m : ℕ, 1 ≤ m → ∀ x, F m x ≤ (m : ℝ) ^ n * (F 2 x + 1)) :
    μ Set.univ = ENNReal.ofReal (C / κ) := by
  let G (m : ℕ) (x : α) := ENNReal.ofReal (F m x / (m : ℝ) ^ n)
  have hG : ∀ m, Measurable (G m) := fun m =>
    ((hF m).div_const _).ennreal_ofReal
  have hGlim : ∀ᵐ x ∂μ, Tendsto (fun m => G m x) atTop (𝓝 (ENNReal.ofReal κ)) :=
    hlim.mono fun _ hx => (ENNReal.continuous_ofReal.tendsto κ).comp hx
  have hmean : Tendsto (fun m => ∫⁻ x, G m x ∂μ) atTop (𝓝 (ENNReal.ofReal C)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hp : 0 < (m : ℝ) ^ n := by positivity
    have he : G m = fun x => ENNReal.ofReal ((m : ℝ) ^ n)⁻¹ * ENNReal.ofReal (F m x) := by
      funext x
      unfold G
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint m hm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), mul_comm C, inv_mul_cancel_left₀ hp.ne']
  -- Fatou precedes any use of an integrable constant.
  have hfatou : ENNReal.ofReal κ * μ Set.univ ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ _ : α, ENNReal.ofReal κ ∂μ := (lintegral_const _).symm
      _ = ∫⁻ x, liminf (fun m => G m x) atTop ∂μ :=
        lintegral_congr_ae (hGlim.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun m => ∫⁻ x, G m x ∂μ) atTop := lintegral_liminf_le hG
      _ = _ := hmean.liminf_eq
  have hk := (ENNReal.ofReal_pos.mpr hκ).ne'
  have hfin : μ Set.univ ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top hk] at hfatou
    exact (not_le.mpr ENNReal.ofReal_lt_top) hfatou
  let B (x : α) := ENNReal.ofReal (F 2 x + 1)
  have hB : (∫⁻ x, B x ∂μ) ≠ ∞ := by
    have he : B = fun x => ENNReal.ofReal (F 2 x) + 1 := by
      funext x
      unfold B
      rw [ENNReal.ofReal_add (hnn 2 x) zero_le_one, ENNReal.ofReal_one]
    rw [he, lintegral_add_left (hF 2).ennreal_ofReal, hint 2 (by decide),
      lintegral_const, one_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩
  have hdom : ∀ᶠ m in atTop, ∀ᵐ x ∂μ, G m x ≤ B x := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    refine Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (show 0 < (m : ℝ) ^ n by positivity), mul_comm]
    exact hbound m hm x
  have hconv := tendsto_lintegral_filter_of_dominated_convergence
    (f := fun _ : α => ENNReal.ofReal κ) B (Eventually.of_forall hG) hdom hB hGlim
  have hmass := tendsto_nhds_unique hconv hmean
  rw [lintegral_const] at hmass
  rw [ENNReal.ofReal_div_of_pos hκ, ENNReal.div_eq_inv_mul, ← hmass, ← mul_assoc,
    ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_mul]

end GrossCrossings.Directional.HaarMeanLimit
