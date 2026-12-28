import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith

/-!
# A quantitative dyadic version of the Bertrand argument

Retain the factors indexed by all primes in (n,2n] in the central
binomial coefficient. We bound each by 2n, and use the primorial
inequality below 2n/3.
-/

namespace GrossCrossings.Directional.Arrival
open Finset Nat

def population (n : ℕ) : Finset ℕ := (Ioc n (2*n)).filter Nat.Prime

theorem mem_population {p n : ℕ} :
    p ∈ population n ↔ p.Prime ∧ n < p ∧ p ≤ 2*n := by
  rw [population,mem_filter,mem_Ioc,and_comm]

private theorem binom_piece {p n : ℕ} (hn : 2 < n) (hp : p ≤ 2*n) :
    p ^ n.centralBinom.factorization p ≤
      (if p ∈ Icc 1 (Nat.sqrt (2*n)) then 2*n else 1) *
      (if p ∈ (range (2*n/3+1)).filter Nat.Prime then p else 1) *
      (if p ∈ population n then 2*n else 1) := by
  have h1 : 1 ≤ 2*n := by omega
  have hlo : 1 ≤ (if p ∈ Icc 1 (Nat.sqrt (2*n)) then 2*n else 1) := by split <;> omega
  have hmid : 1 ≤ (if p ∈ (range (2*n/3+1)).filter Nat.Prime then p else 1) := by
    split
    · rename_i h
      exact (mem_filter.mp h).2.one_lt.le
    · exact le_rfl
  have hhi : 1 ≤ (if p ∈ population n then 2*n else 1) := by split <;> omega
  have h := Nat.mul_pos (Nat.mul_pos hlo hmid) hhi
  by_cases hpr : p.Prime
  · have hp1 := hpr.one_lt.le
    have hall : p ^ n.centralBinom.factorization p ≤ 2*n :=
      Nat.pow_factorization_choose_le h1
    by_cases hbig : n < p
    · apply hall.trans
      rw [if_pos (mem_population.mpr ⟨hpr,hbig,hp⟩)]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hlo hmid)
    by_cases hmed : p ≤ 2*n/3
    · by_cases hsmall : p ≤ Nat.sqrt (2*n)
      · apply hall.trans
        rw [if_pos (mem_Icc.mpr ⟨hp1,hsmall⟩)]
        exact (Nat.le_mul_of_pos_right _ hmid).trans (Nat.le_mul_of_pos_right _ hhi)
      · have hk : n.centralBinom.factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hsmall))
        apply ((Nat.pow_le_pow_right hp1 hk).trans (pow_one p).le).trans
        rw [if_pos (mem_filter.mpr ⟨mem_range.mpr (by omega : p < 2*n/3+1),hpr⟩)]
        exact (Nat.le_mul_of_pos_left _ hlo).trans (Nat.le_mul_of_pos_right _ hhi)
    · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn
          (le_of_not_gt hbig) (by omega),_root_.pow_zero]
      exact h
  · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpr,_root_.pow_zero]
    exact h

private theorem prod_mask {s t : Finset ℕ} (hst : t ⊆ s) (f : ℕ → ℕ) :
    (∏ p ∈ s, if p ∈ t then f p else 1) = ∏ p ∈ t, f p := by
  rw [← prod_filter]
  have he : s.filter (· ∈ t) = t := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun hp => hst hp))
  rw [he]

theorem central_bound {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^(population n).card := by
  have hsmall : Icc 1 (Nat.sqrt (2*n)) ⊆ range (2*n+1) := by
    intro p h
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp h).2.trans (Nat.sqrt_le_self _)))
  have hmid : (range (2*n/3+1)).filter Nat.Prime ⊆ range (2*n+1) := by
    intro p h
    exact mem_range.mpr ((mem_range.mp (mem_filter.mp h).1).trans_le (by omega))
  have hpop : population n ⊆ range (2*n+1) := by
    intro p h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_population.mp h).2.2)
  apply (n.prod_pow_factorization_centralBinom.symm.le).trans
  apply (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h =>
    binom_piece hn (Nat.le_of_lt_succ (mem_range.mp h)))).trans
  rw [prod_mul_distrib, prod_mul_distrib,prod_mask hsmall (fun _ => 2*n),
    prod_mask hmid (fun p => p), prod_mask hpop (fun _ => 2*n),prod_const,prod_const,Nat.card_Icc,
    Nat.add_sub_cancel]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _))

end GrossCrossings.Directional.Arrival
