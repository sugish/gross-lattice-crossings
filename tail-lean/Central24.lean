import Kernel24
import PeriodicMellin
import MellinPositive
import ZetaHalf
import PrimitiveOrder

/-!
# Real nonvanishing for all eight characters modulo 24

For a nonprincipal character, one full period gives a kernel with positive
real part. Its Mellin transform agrees with Gamma times the L-function by
absolute convergence, then by continuation. The principal case uses the
sign of zeta and preservation of analytic order in level change. None of
these arguments requires the compact zero theorem.
-/

noncomputable section
namespace Central24
open DirichletCharacter GrossTail24 Kernel24 GrossSeries24 MeasureTheory

/-- Sum a periodic sequence by separating the first 24 terms. -/
theorem geometric (χ : Char24) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => χ (n : ℕ) * z ^ n)
      ((∑ n ∈ Finset.range 24, χ (n : ℕ) * z ^ n) / (1 - z^24)) := by
  let f (n : ℕ) := χ (n : ℕ) * z^n
  have hs : Summable f := by
    apply (summable_geometric_of_norm_lt_one hz).norm.of_norm_bounded
    intro n
    rw [show f n = _ from rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one n)
  have shift (n : ℕ) : f (n+24) = f n * z^24 := by
    have h24 : ((24 : ℕ) : ZMod 24) = 0 := ZMod.natCast_self 24
    simp only [f, Nat.cast_add, h24, add_zero, pow_add, mul_assoc]
  have tail : (∑' n, f (n + 24)) = (∑' n, f n) * z^24 := by
    simp_rw [shift, tsum_mul_right]
  have H := hs.sum_add_tsum_nat_add 24
  rw [tail] at H
  have hd : 1 - z^24 ≠ 0 := by
    have h : ‖z^24‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
    intro e
    rw [← sub_eq_zero.mp e, norm_one] at h
    exact lt_irrefl _ h
  apply hs.hasSum_iff.mpr
  change (∑' n, f n) = (∑ n ∈ Finset.range 24, f n) / (1 - z^24)
  rw [eq_div_iff hd, mul_sub, mul_one]
  exact sub_eq_iff_eq_add.mpr H.symm

theorem kernel_hasSum (χ : Char24) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => χ n * (Real.exp (-(n:ℝ)*t) : ℂ)) (kernel χ t) := by
  have h : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have eq (n : ℕ) : (Real.exp (-(n:ℝ)*t) : ℂ) = (Real.exp (-t) : ℂ)^n := by
    rw [show -(n:ℝ)*t = (n:ℝ)*(-t) by ring, Real.exp_nat_mul, Complex.ofReal_pow]
  simp_rw [eq]
  exact geometric χ h

theorem nonprincipal (χ : Char24) (hχ : χ ≠ 1) {σ : ℝ} (h₀ : 0 < σ) :
    LFunction χ (σ:ℂ) ≠ 0 := by
  have hm : Measurable (kernel χ) := by
    unfold kernel
    fun_prop
  exact MellinPositive.G_ne_zero (D := 4) hm.aestronglyMeasurable
    (fun {_} ht => (kernel_bounds χ hχ ht).2)
    (fun _ ht => (kernel_bounds χ hχ ht).1)
    (differentiable_LFunction hχ).differentiableOn
    (PeriodicMellin.ofChar χ (kernel χ) (kernel_hasSum χ)) h₀

theorem principal {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    entireL (1 : Char24) (σ:ℂ) ≠ 0 := by
  apply (tendsto_sub_mul_logDeriv_entireL (1 : Char24) (s := (σ:ℂ))).1.mp
  rw [PrimitiveOrder.conductorOne _ conductor_one (s := (σ:ℂ)) h₀ h₁]
  simp only [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr (ZetaHalf.real_nonzero h₀ h₁)),
    ENat.toNat_zero]

/-- No zero of any pole-removed function on the open real strip. -/
theorem entire_nonzero (χ : Char24) {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    entireL χ (σ:ℂ) ≠ 0 := by
  by_cases hχ : χ = 1
  · subst χ; exact principal h₀ h₁
  rw [entireL, ite_eq_right hχ]
  exact nonprincipal χ hχ h₀

/-- No zero of any original Dirichlet L-function on the open real strip. -/
theorem L_nonzero (χ : Char24) {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    LFunction χ (σ:ℂ) ≠ 0 := by
  have ho := analyticOrderAt_eq_zero.mpr (.inr (entire_nonzero χ h₀ h₁))
  rw [GrossProjection24.preserveOrder χ (ρ := (σ:ℂ)) h₁] at ho
  exact (analyticInStrip 24 χ (s := (σ:ℂ)) h₁).analyticOrderAt_eq_zero.mp ho

/-- In particular there is no constant frequency, including at σ = 1/2. -/
theorem four_real_zero {σ : ℝ} (h₀ : 0 < σ) :
    four coeff (σ:ℂ) = 0 := by
  have hm (χ : Char24) : analyticOrderNatAt (entireL χ) (σ:ℂ) = 0 := by
    apply (tendsto_sub_mul_logDeriv_entireL χ (s := (σ:ℂ))).1.mpr
    rcases lt_or_ge σ 1 with h | h
    · exact entire_nonzero χ h₀ h
    · exact entireL_ne_zero χ h
  simp [four,coeff,hm]

end Central24
end

#print axioms Central24.geometric
#print axioms Central24.nonprincipal
#print axioms Central24.principal
#print axioms Central24.entire_nonzero
#print axioms Central24.L_nonzero
#print axioms Central24.four_real_zero
