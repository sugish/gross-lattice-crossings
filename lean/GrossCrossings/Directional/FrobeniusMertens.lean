import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary prime sums for the Frobenius tail

The first term of Legendre's formula for a factorial suffices.
No asymptotic estimate for the number of primes is needed.
-/

namespace GrossCrossings.Directional.FrobeniusMertens

open Finset Real

private theorem log_nonneg_prime {p : ℕ} (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)

private theorem factorial_term {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / 2 * (log p / p) ≤ (n.factorial.factorization p : ℝ) * log p := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hdiv : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using (single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
  have hfac : n ≤ n.factorial.factorization p * (2 * p) := by
    calc
      n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
      _ ≤ p * (n / p) + p * (n / p) := Nat.add_le_add_right
        ((Nat.mod_lt _ hp.pos).le.trans (Nat.le_mul_of_pos_right _ (Nat.div_pos hpn hp.pos))) _
      _ = n / p * (2 * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hdiv
  rw [show (n : ℝ) / 2 * (log p / p) = n / (2 * (p : ℝ)) * log p by ring]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg_prime hp)
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hfac)

/-- The weighted Mertens upper bound with an explicit constant, also for 1 ≤ x < 2. -/
theorem log_sum {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, log p / p ≤ 2 * log x := by
  let n := ⌊x⌋₊
  let P := (range (n + 1)).filter Nat.Prime
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx' : (n : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hsub : P ⊆ n.factorial.primeFactors := by
    intro p h
    obtain ⟨hm, hpr⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_factorial hpr.pos
      (Nat.le_of_lt_succ (mem_range.mp hm)), Nat.factorial_ne_zero _⟩
  apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) / 2 by positivity)).mp
  calc
    _ ≤ ∑ p ∈ P, (n.factorial.factorization p : ℝ) * log p := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro p h
      obtain ⟨hm, hpr⟩ := mem_filter.mp h
      exact factorial_term hpr (Nat.le_of_lt_succ (mem_range.mp hm))
    _ ≤ log n.factorial := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      exact sum_le_sum_of_subset_of_nonneg hsub fun p h _ =>
        mul_nonneg (Nat.cast_nonneg _) (log_nonneg_prime (Nat.prime_of_mem_primeFactors h))
    _ ≤ log ((n : ℝ) ^ n) :=
      log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by exact_mod_cast Nat.factorial_le_pow n)
    _ ≤ (n : ℝ) / 2 * (2 * log x) := by
      rw [log_pow]
      exact (mul_le_mul_of_nonneg_left (log_le_log hp hx') hp.le).trans_eq (by ring)

/-- Use |exp u - 1| ≤ 2 |u| only for 0 ≤ u ≤ 1. -/
theorem exp_sum_le_four (q : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∑ p ∈ q.primeFactors.filter (fun p : ℕ => log p ≤ A), (exp (log p / A) - 1) / p ≤ 4 := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  let P := q.primeFactors.filter (fun p : ℕ => log p ≤ A)
  have hsub : P ⊆ (range (⌊exp A⌋₊ + 1)).filter Nat.Prime := by
    intro p h
    obtain ⟨hm, hl⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primeFactors hm
    have hle := exp_le_exp.mpr hl
    rw [exp_log (Nat.cast_pos.mpr hp.pos)] at hle
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)), hp⟩
  have hsum : (∑ p ∈ P, log p / p) ≤ 2 * A := by
    have hm := log_sum (one_le_exp ha.le)
    rw [log_exp] at hm
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) hm
    intro p h _
    exact div_nonneg (log_nonneg_prime (mem_filter.mp h).2) (Nat.cast_nonneg _)
  calc
    _ ≤ (2 / A) * ∑ p ∈ P, log p / p := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro p h
      obtain ⟨hm, hl⟩ := mem_filter.mp h
      have hp := Nat.prime_of_mem_primeFactors hm
      have hx := div_nonneg (log_nonneg_prime hp) ha.le
      have he := abs_exp_sub_one_le (x := log p / A)
        (by rw [abs_of_nonneg hx]; exact (div_le_one ha).mpr hl)
      rw [abs_of_nonneg hx] at he
      exact (div_le_div_of_nonneg_right ((le_abs_self _).trans he)
        (Nat.cast_nonneg p)).trans_eq (by ring)
    _ ≤ (2 / A) * (2 * A) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 := by rw [div_mul_eq_mul_div, div_eq_iff ha.ne']; ring

theorem exp_sum (q : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∑ p ∈ q.primeFactors.filter (fun p : ℕ => log p ≤ A), (exp (log p / A) - 1) / p ≤ 6 :=
  (exp_sum_le_four q hA).trans (by norm_num)

end GrossCrossings.Directional.FrobeniusMertens
