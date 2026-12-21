import GrossCrossings.Directional.FrobeniusMoments
import GrossCrossings.Directional.FrobeniusComparison
import GrossCrossings.Directional.FrobeniusBandSupport

/-!
# Critical moment upper bounds at a fixed last coordinate

The dyadic estimate counts at most a logarithmic number of nonempty layers.
All constants are explicit. The same bounds apply to any family of moduli
with uniformly bounded weak constants.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusMoments
open GrossCrossings.Directional.FrobeniusComparison
open GrossCrossings.Directional.FrobeniusTailLower
open GrossCrossings.Directional.FrobeniusBandWeak

namespace GrossCrossings.Directional.FrobeniusMomentUpper

variable {n q : ℕ}

/-- The loss from summing the fixed-modulus weak estimate over the grid. -/
noncomputable def K (n : ℕ) : ℝ := 2 ^ n * ((n : ℝ) + 3) / Real.log 2

theorem K_pos (n : ℕ) : 0 < K n :=
  div_pos (by positivity) (Real.log_pos (by norm_num))

/-- The support bound gives a logarithmic number of geometric layers. -/
theorem terminal_le (hn : 0 < n) (hq : 1 < q) :
    (terminal n q : ℝ) ≤ ((n : ℝ) + 3) * Real.log q / Real.log 2 := by
  have hnq : n ≤ q ^ n :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq n)
  have he : 2 ^ terminal n q ≤ q ^ (n + 3) := by
    unfold terminal
    rw [pow_succ]
    calc
      _ ≤ n * q ^ 2 * q :=
        Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) hq
      _ ≤ q ^ n * q ^ 2 * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnq)
      _ = _ := by rw [← pow_add, ← pow_succ]
  have he' : (2 : ℝ) ^ terminal n q ≤ (q : ℝ) ^ (n + 3) := by exact_mod_cast he
  have hlog := Real.log_le_log (by positivity) he'
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

/-- The initial unit in the layer sum can be absorbed because `C ≥ 1`. -/
theorem moment_le_terminal (hn : 0 < n) (hq : 0 < q) :
    moment (Fin n) q ≤ (2 : ℝ) ^ n * ((terminal n q : ℝ) * C (Fin n) q) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsum : (∑ j ∈ range (terminal n q), weak (Fin n) q ((2 : ℝ) ^ j)) ≤
      (terminal n q : ℝ) * C (Fin n) q := by
    refine (sum_le_sum (g := fun _ => C (Fin n) q) (fun j _ => weak_le_C _ _ (by positivity))).trans ?_
    rw [sum_const, nsmul_eq_mul, card_range]
  have hN : (1 : ℝ) ≤ terminal n q := by exact_mod_cast (show 1 ≤ terminal n q by unfold terminal; omega)
  have hNC := one_le_mul_of_one_le_of_one_le hN (one_le_C (Fin n) hq)
  have hp : 0 ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  refine (dyadic_sandwich (ι := Fin n) hq).1.trans ?_
  rw [grid, Fintype.card_fin]
  refine (add_le_add hNC (mul_le_mul_of_nonneg_left hsum hp)).trans_eq ?_
  ring

/-- Uniform weak constants give a logarithmic critical moment, including
the endpoint `q = 2`. -/
theorem of_C (hn : 0 < n) (hq : 1 < q) {B : ℝ} (h : C (Fin n) q ≤ B) :
    moment (Fin n) q ≤ K n * B * Real.log q := by
  have hq₀ : 0 < q := by omega
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine (moment_le_terminal hn hq₀).trans ?_
  have ha := mul_le_mul (terminal_le hn hq) h (zero_le_one.trans (one_le_C (Fin n) hq₀))
    ((Nat.cast_nonneg _).trans (terminal_le hn hq))
  refine (mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans_eq ?_
  unfold K
  ring

/-- A fully explicit estimate in terms of the arithmetic weak norm. -/
theorem via_gcdWeak (hn : 2 ≤ n) (hq : 1 < q) :
    moment (Fin n) q ≤ K n * (upperFactor n * (1 + gcdWeak (n - 2) q)) * Real.log q :=
  of_C (by omega) hq (fixed_modulus hn hq).2

/-- In dimension two the logarithmic upper bound holds for every modulus. -/
theorem two (hq : 1 < q) :
    moment (Fin 2) q ≤ K 2 * (upperFactor 2 * 2) * Real.log q := by
  refine of_C (by decide) hq ((fixed_modulus (n := 2) le_rfl hq).2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (upperFactor_pos _ (by decide)).le
  have h := gcdWeak_zero_le_one (q := q) (by omega)
  change 1 + gcdWeak 0 q ≤ 2
  linarith

/-- The prime-band comparison is isolated in the premise `hC`; all
subsequent estimates are independent of its proof. -/
theorem of_P (hn : 2 ≤ n) (hq : 1 < q) {U B : ℝ} (hU : 0 ≤ U)
    (hC : C (Fin n) q ≤ U * (1 + P (n - 2) q)) (hP : P (n - 2) q ≤ B) :
    moment (Fin n) q ≤ K n * (U * (1 + B)) * Real.log q :=
  of_C (by omega) hq (hC.trans (mul_le_mul_of_nonneg_left (add_le_add_right hP _) hU))

/-- A uniform bound on the number of distinct prime divisors suffices,
regardless of their multiplicities. -/
theorem of_primeFactors (hn : 2 ≤ n) (hq : 1 < q) {U : ℝ} (hU : 0 ≤ U)
    (hC : C (Fin n) q ≤ U * (1 + P (n - 2) q))
    {k : ℕ} (hk : q.primeFactors.card ≤ k) :
    moment (Fin n) q ≤
      K n * (U * (1 + ((n - 2).factorial : ℝ) * k)) * Real.log q :=
  of_P hn hq hU hC ((P_le_factorial_mul_card _ _).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)))

end GrossCrossings.Directional.FrobeniusMomentUpper
