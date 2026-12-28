import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The radial factor from positive integer multiples of one column -/

namespace GrossCrossings.Directional.HaarZeta

noncomputable section

variable {n : ℕ} {C R : ℝ}

/-- The real series uses strictly positive multiples, starting at one. -/
theorem zeta_pnat (hn : 2 ≤ n) :
    (∑' k : ℕ+, 1 / (k:ℝ)^n) = (riemannZeta (n:ℂ)).re := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < n from hn)
  have he : riemannZeta (n:ℂ) = ((∑' k : ℕ, 1 / (k:ℝ)^n : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hn, Complex.ofReal_tsum]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [he, Complex.ofReal_re, hs.tsum_eq_zero_add,
    tsum_pnat_eq_tsum_succ (f := fun k => 1 / (k:ℝ)^n)]
  simp [zero_pow (show n ≠ 0 by omega)]

theorem zeta_pos (hn : 2 ≤ n) : 0 < (riemannZeta (n:ℂ)).re := by
  rw [← zeta_pnat hn]
  have hs : Summable (fun k : ℕ+ => 1 / (k:ℝ)^n) :=
    (Real.summable_one_div_nat_pow.mpr hn).comp_injective
      (show Function.Injective (fun k : ℕ+ => (k : ℕ)) from Subtype.val_injective)
  exact hs.tsum_pos (fun _ => by positivity) 1 (by norm_num)

/-- A single radial expansion of a homogeneous mass in dimension n. -/
theorem radial (hn : 2 ≤ n) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    (∑' k : ℕ+, ENNReal.ofReal (C * (R / (k:ℝ))^n)) =
      ENNReal.ofReal ((C * (riemannZeta (n:ℂ)).re) * R^n) := by
  have hs : Summable (fun k : ℕ+ => 1 / (k:ℝ)^n) :=
    (Real.summable_one_div_nat_pow.mpr hn).comp_injective
      (show Function.Injective (fun k : ℕ+ => (k : ℕ)) from Subtype.val_injective)
  rw [← zeta_pnat hn, ← tsum_mul_left, ← tsum_mul_right,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((hs.mul_left C).mul_right (R^n))]
  refine tsum_congr fun k => congrArg ENNReal.ofReal ?_
  rw [div_pow]
  ring

/-- The product is empty in dimension one. -/
def Z (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (n - 1), (riemannZeta ((j:ℂ) + 2)).re

@[simp] theorem Z_one : Z 1 = 1 := by simp [Z]

theorem Z_pos (n : ℕ) : 0 < Z n := by
  apply Finset.prod_pos
  intro j _
  simpa using zeta_pos (n := j+2) (by omega)

theorem Z_succ (hn : 1 ≤ n) :
    Z (n+1) = Z n * (riemannZeta ((n:ℂ) + 1)).re := by
  unfold Z
  rw [show n+1-1 = n-1+1 by omega,Finset.prod_range_succ]
  have he : ((n-1 : ℕ) : ℂ) + 2 = n + 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [he]

end
end GrossCrossings.Directional.HaarZeta
