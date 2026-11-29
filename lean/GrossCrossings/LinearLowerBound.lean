import GrossCrossings.Proposition61
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace GrossCrossings.Proposition61

open Ambient GrossShells

/-- In each progression there are arbitrarily large primes for which a pair of
nonconjugate maximal orders has equal ordinary and primitive multiplicities
throughout the open interval 15n < 4p. -/
theorem arbitrarily_large_equal_range (bound r : ℕ) (hr : r = 11 ∨ r = 14) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ 59 ≤ p ∧ p % 15 = r ∧
      ∃ A B : Subring (AlgebraAt (p : ℤ)), ∃ pos neg : ℤ,
        ExactOrderPair A B pos neg ∧
        ∀ flag n, 15*n < 4*(p : ℤ) → count A flag n = count B flag n := by
  have hcop : r.Coprime 15 := by rcases hr with rfl | rfl <;> decide
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max bound 59) (by decide : 15 ≠ 0) hcop
  have hs : 59 ≤ p := ((le_max_right bound 59).trans_lt hgt).le
  have heq : p % 15 = r := by
    change p % 15 = r % 15 at hmod
    rwa [Nat.mod_eq_of_lt (show r < 15 by omega)] at hmod
  have hres : p % 15 = 14 ∨ p % 15 = 11 := by omega
  obtain ⟨A,B,hAB⟩ := proposition_6_1 p hp hs hres
  refine ⟨p, (le_max_left bound 59).trans_lt hgt, hp, hs, heq, A, B, _, _, hAB, ?_⟩
  intro flag n hn
  obtain ⟨_, _, hpos, hneg⟩ := hAB.crossings flag
  have h : (count A flag n : ℤ) - (count B flag n : ℤ) ≤ 0 :=
    hpos n (by split <;> omega)
  have h' : 0 ≤ (count A flag n : ℤ) - (count B flag n : ℤ) :=
    hneg n (by split <;> omega)
  exact_mod_cast sub_eq_zero.mp (le_antisymm h h')

end GrossCrossings.Proposition61
