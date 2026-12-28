import GrossCrossings.Directional.BlockUnitKernel
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

/-!
# Finite Möbius identities for the unit condition

The first expansion is valid for signed values of the linear coordinate,
including zero. The second identifies the exact main term by inverting
the divisor sum for the totient.
-/

namespace GrossCrossings.Directional.BlockUnit

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {D : ℕ}

theorem mobius_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  change (μ * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
    (1 : ArithmeticFunction ℤ) n at h
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => μ i *
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) j)] at h
  have he : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
    refine Eq.trans (sum_congr rfl ?_) h
    intro d hd
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)
    simp [ArithmeticFunction.zeta_apply, hpos.ne']
  rw [← Int.cast_sum, he]
  split <;> simp

open Classical in
theorem unit_indicator (hD : D ≠ 0) (z : ℤ) :
    (if IsCoprime (D:ℤ) z then (1:ℝ) else 0) =
      ∑ d ∈ D.divisors, if (d:ℤ) ∣ z then (μ d : ℝ) else 0 := by
  have hg : Nat.gcd D z.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hD)).ne'
  have he : D.divisors.filter (fun d : ℕ => (d:ℤ) ∣ z) = (D.gcd z.natAbs).divisors := by
    ext d
    simp [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      ← Int.natAbs_dvd_natAbs (a := d) (b := z), hD, hg]
  rw [← sum_filter, he, mobius_divisor_sum]
  simp [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs]

theorem totient_ratio (hD : D ≠ 0) :
    ∑ d ∈ D.divisors, (μ d : ℝ) / d = (D.totient:ℝ) / D := by
  have h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, ((d.totient:ℕ):ℝ) = n := by
    intro n _
    rw [← Nat.cast_sum, Nat.sum_totient]
  have hi := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (n.totient:ℝ)) (g := fun n => (n:ℝ))).mp h D (Nat.pos_of_ne_zero hD)
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (μ i:ℝ) * j)] at hi
  rw [← hi, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro d hd
  have hd₀ : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hD₀ : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 hd₀]
  field_simp

end GrossCrossings.Directional.BlockUnit
