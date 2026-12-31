import GrossCrossings.Directional.LensSylowTail42
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Period of the simultaneous prime-power conditions

Each threshold is a power of its own prime. The product therefore
encodes all divisibility conditions, including the empty family.
-/

namespace GrossCrossings.Directional.LensSylow39

def period (N k : ℕ) : ℕ := ∏ p ∈ N.primeFactors, threshold N k p

theorem period_dvd {N k m : ℕ} :
    period N k ∣ m ↔ ∀ p ∈ N.primeFactors, threshold N k p ∣ m := by
  unfold period
  constructor
  · exact fun h _ hp => (Finset.dvd_prod_of_mem _ hp).trans h
  · refine Finset.prod_dvd_of_isRelPrime ?_
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq)

theorem period_pos (N k : ℕ) : 0 < period N k :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem le_threshold {N k p : ℕ} (hp : 1 < p) : k ≤ threshold N k p :=
  (Nat.le_pow_clog hp k).trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp)
    (Nat.le_add_left _ _))

theorem period_bound (N k : ℕ) : k ^ N.primeFactors.card ≤ period N k := by
  calc
    _ = ∏ _p ∈ N.primeFactors, k := (Finset.prod_const _).symm
    _ ≤ period N k := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      fun _ hp => le_threshold (Nat.prime_of_mem_primeFactors hp).one_lt

#print axioms period_dvd
#print axioms period_pos
#print axioms period_bound

end GrossCrossings.Directional.LensSylow39
