import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Infinite
import GrossCrossings.Directional.FrobeniusSparse

/-!
# A nested squarefree family with arbitrarily many separated prime factors

At each step adjoin the least prime strictly larger than the square
of the current modulus. Each successive modulus is a proper multiple
of its predecessor and has exactly one additional prime factor.
-/

open Finset GrossCrossings.Directional
open FrobeniusSparse FrobeniusClassification FrobeniusWitness FrobeniusMoments

namespace GrossCrossings.Directional.FrobeniusSparseFamily

/-- The least prime strictly larger than the square of the input. -/
noncomputable def next (q : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (q^2 + 1))

theorem sq_lt_next (q : ℕ) : q ^ 2 < next q :=
  (Nat.find_spec (Nat.exists_infinite_primes (q^2 + 1))).1

theorem next_prime (q : ℕ) : (next q).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (q^2 + 1))).2

theorem next_le {p q : ℕ} (hp : p.Prime) (h : q ^ 2 < p) : next q ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (q^2 + 1)) ⟨h, hp⟩

theorem lt_next (q : ℕ) : q < next q :=
  lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) q) (sq_lt_next q)

theorem coprime_next {q : ℕ} (hq : 0 < q) : q.Coprime (next q) :=
  ((next_prime q).coprime_iff_not_dvd.mpr fun h => (lt_next q).not_ge (Nat.le_of_dvd hq h)).symm

theorem factors_step {q : ℕ} (hq : 0 < q) :
    (q * next q).primeFactors = insert (next q) q.primeFactors := by
  rw [(coprime_next hq).primeFactors_mul, (next_prime q).primeFactors, union_singleton]

theorem separated_step {q : ℕ} (hq : 0 < q) (hs : Separated q) : Separated (q * next q) := by
  intro p hp l hl hlt
  rw [factors_step hq, mem_insert] at hp hl
  rcases hl with rfl | hl
  · rcases hp with h | hp
    · exact False.elim (hlt.ne h)
    · exact (Nat.pow_le_pow_left (Nat.le_of_mem_primeFactors hp) 2).trans (sq_lt_next q).le
  · rcases hp with rfl | hp
    · exact False.elim ((lt_next q).not_ge (hlt.le.trans (Nat.le_of_mem_primeFactors hl)))
    · exact hs p hp l hl hlt

/-- The moduli begin with 1, 2, 10, 1010. -/
noncomputable def Q : ℕ → ℕ
  | 0 => 1
  | k + 1 => Q k * next (Q k)

theorem Q_pos (k : ℕ) : 0 < Q k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos ih (next_prime _).pos

theorem Q_strictMono : StrictMono Q := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Q]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (next_prime (Q k)).one_lt (Q_pos k)

theorem Q_dvd_succ (k : ℕ) : Q k ∣ Q (k + 1) := dvd_mul_right _ _

theorem Q_squarefree (k : ℕ) : Squarefree (Q k) := by
  induction k with
  | zero => exact squarefree_one
  | succ k ih =>
    exact (Nat.squarefree_mul (coprime_next (Q_pos k))).mpr
      ⟨ih, (next_prime _).prime.squarefree⟩

theorem Q_factors (k : ℕ) : (Q k).primeFactors.card = k := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    have h : next (Q k) ∉ (Q k).primeFactors :=
      fun hp => (lt_next _).not_ge (Nat.le_of_mem_primeFactors hp)
    rw [Q, factors_step (Q_pos k), card_insert_of_notMem h, ih]

theorem Q_separated (k : ℕ) : Separated (Q k) := by
  induction k with
  | zero => simp [Separated, Q]
  | succ k ih => exact separated_step (Q_pos k) ih

theorem exists_sparse (k : ℕ) (hk : 0 < k) :
    ∃ q : ℕ, 1 < q ∧ Squarefree q ∧ q.primeFactors.card = k ∧ Separated q :=
  ⟨Q k, Q_strictMono hk, Q_squarefree k, Q_factors k, Q_separated k⟩

theorem Q_sparse (k : ℕ) : Sparse (Q k) 1 := sparse_one (Q_separated k)

/-- The same sequence works in every dimension, with constants independent of k. -/
theorem Q_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    C (Fin n) (Q k) ≤ upperFactor n * (1 + ((n - 2).factorial : ℝ)) ∧
    moment (Fin n) (Q k) ≤ FrobeniusMomentUpper.K n *
      (upperFactor n * (1 + ((n - 2).factorial : ℝ))) * Real.log (Q k) :=
  separated_bounds hn (Q_strictMono hk) (Q_separated k)

end GrossCrossings.Directional.FrobeniusSparseFamily
