import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Horizontal discrepancy for a common vertical fiber

In Section 2 of `poisson-fiber-inputs.md`, a signed horizontal sum is uniform
on the residues modulo `Q` coprime to a divisor `D`. This file bounds the
normalized inclusion-exclusion error, including the cases `D = 1` and `Q = 1`.
-/

open Finset

namespace GrossCrossings.Directional.SignFiberHorizontalRate

noncomputable section

/-- Squared losses in the prime-by-prime estimate. Only 2, 3 and 5 cost anything. -/
private def loss (p : ℕ) : ℝ :=
  (if p = 2 then 8 else 1) * (if p = 3 then 3 else 1) * (if p = 5 then 5/4 else 1)

private theorem loss_prod (S : Finset ℕ) : (∏ p ∈ S, loss p) ≤ 30 := by
  unfold loss
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq', prod_ite_eq']
  split_ifs <;> norm_num

private theorem prime_loss {p : ℕ} (hp : p.Prime) :
    (2 / (1 - 1 / (p : ℝ))) ^ 2 ≤ (p : ℝ) * loss p := by
  by_cases h2 : p = 2
  · subst p
    norm_num [loss]
  by_cases h3 : p = 3
  · subst p
    norm_num [loss]
  by_cases h5 : p = 5
  · subst p
    norm_num [loss]
  have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have hp6 : (6 : ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 6 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h : 4 * (p : ℝ) ≤ ((p : ℝ) - 1)^2 := by
    nlinarith [mul_nonneg hp0.le (show (0 : ℝ) ≤ (p : ℝ) - 6 by linarith)]
  simp only [loss, if_neg h2, if_neg h3, if_neg h5, mul_one]
  rw [show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p by rw [sub_div, div_self hp0.ne'],
    div_div_eq_mul_div, div_pow, div_le_iff₀ (sq_pos_of_pos hp1)]
  nlinarith [mul_le_mul_of_nonneg_left h hp0.le]

/-- The squared numerator after removing the local densities is at most
`30` times the radical, hence at most `30 * D`. -/
theorem squared_rate {D : ℕ} (hD : 0 < D) :
    ((2 : ℝ)^D.primeFactors.card / ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ))) ^ 2 ≤
      (D : ℝ) * 30 := by
  rw [← prod_const, ← prod_div_distrib, ← prod_pow]
  refine (prod_le_prod (fun _ _ => sq_nonneg _)
    (fun _ hp => prime_loss (Nat.prime_of_mem_primeFactors hp))).trans ?_
  rw [prod_mul_distrib]
  have hrad : (∏ p ∈ D.primeFactors, (p : ℝ)) ≤ (D : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
  exact mul_le_mul_of_nonneg_right hrad (by
    refine prod_nonneg (fun i _ => ?_)
    unfold loss
    split_ifs <;> norm_num) |>.trans (mul_le_mul_of_nonneg_left (loss_prod _) (by positivity))

/-- The exact denominator for a divisor `D` of the horizontal modulus. -/
theorem denominator_eq {Q D : ℕ} (h : D ∣ Q) :
    (↑(Q / D * D.totient) : ℝ) =
      (Q : ℝ) * ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ)) := by
  have ht := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors D)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at ht
  simp only [one_div]
  rw [Nat.cast_mul, ht, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h]

/-- Explicit form of the horizontal rate in Lemma 2. -/
theorem horizontal_rate {Q D : ℕ} (hQ : 0 < Q) (h : D ∣ Q) :
    (2 : ℝ)^D.primeFactors.card / ((Q : ℝ) * ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ))) ≤
      Real.sqrt 30 / Real.sqrt Q := by
  have hD := Nat.pos_of_dvd_of_pos h hQ
  have hq : (0 : ℝ) < Q := by positivity
  have hsq := (squared_rate hD).trans
    (mul_le_mul_of_nonneg_right (show (D : ℝ) ≤ Q by exact_mod_cast Nat.le_of_dvd hQ h)
      (by norm_num))
  rw [mul_comm (Q : ℝ), ← div_div]
  refine (div_le_div_of_nonneg_right
    (le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (by positivity))
    hq.le).trans ?_
  rw [Real.sqrt_mul hq.le]
  apply le_of_eq
  rw [div_eq_div_iff hq.ne' (Real.sqrt_pos.mpr hq).ne']
  calc
    _ = Real.sqrt 30 * Real.sqrt Q ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hq.le]

/-- Divide a counting error by the number of admissible residues. -/
theorem probability_rate {Q D k : ℕ} {V : ℝ} (hQ : 0 < Q) (h : D ∣ Q)
    (he : |(k : ℝ) - V * (↑(Q / D * D.totient) : ℝ)| ≤ (2 : ℝ)^D.primeFactors.card) :
    |(k : ℝ) / (↑(Q / D * D.totient) : ℝ) - V| ≤ Real.sqrt 30 / Real.sqrt Q := by
  have hD := Nat.pos_of_dvd_of_pos h hQ
  have hd : (0 : ℝ) < ↑(Q / D * D.totient) := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hQ h) hD) (Nat.totient_pos.mpr hD))
  have hr := horizontal_rate hQ h
  rw [← denominator_eq h] at hr
  have heq : (k : ℝ) / (↑(Q / D * D.totient) : ℝ) - V =
      ((k : ℝ) - V * (↑(Q / D * D.totient) : ℝ)) / (↑(Q / D * D.totient) : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
  rw [heq, abs_div, abs_of_pos hd]
  exact (div_le_div_of_nonneg_right he hd.le).trans hr

/-- Sharpness of the *arithmetic factor* in the bound.
This does not assert that the arc discrepancy attains the bound. -/
theorem rate_at_thirty :
    (2 : ℝ)^(30 : ℕ).primeFactors.card /
      ((30 : ℝ) * ∏ p ∈ (30 : ℕ).primeFactors, (1 - 1 / (p : ℝ))) =
        Real.sqrt 30 / Real.sqrt 30 := by
  have heq := denominator_eq (dvd_refl (30 : ℕ))
  rw [show ((30 : ℕ) : ℝ) = 30 by norm_num] at heq
  have hc : (30 : ℕ).primeFactors.card = 3 := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  rw [← heq, hc,
    show (30 / 30 * (30 : ℕ).totient) = 8 by decide, div_self (by positivity : Real.sqrt 30 ≠ 0)]
  norm_num

end

end GrossCrossings.Directional.SignFiberHorizontalRate
