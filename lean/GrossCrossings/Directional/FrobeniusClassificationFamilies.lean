import GrossCrossings.Directional.FrobeniusClassification
import GrossCrossings.Directional.FrobeniusFamilies
import GrossCrossings.Directional.FrobeniusMomentUpper

/-!
# Consequences of the fixed-maximum classification

Replacing q by its radical preserves the order of the weak tail.
Families with a bounded number of distinct prime divisors have a
uniformly bounded weak tail and a logarithmic critical moment bound.
-/

namespace GrossCrossings.Directional.FrobeniusClassification

open FrobeniusWitness FrobeniusMoments FrobeniusFamilies UniqueFactorizationMonoid

variable {n q k : ℕ}

/-- Repeated prime factors affect the weak constant by at most
a factor depending only on the dimension, in either direction. -/
theorem radical_compare (hn : 2 ≤ n) (hq : 1 < q) :
    C (Fin n) q ≤ upperFactor n * lowerFactor n * C (Fin n) (radical q) ∧
    C (Fin n) (radical q) ≤ upperFactor n * lowerFactor n * C (Fin n) q :=
  radical_compare_of hq (fun _ h => upper hn h) (fun _ h => lower hn h)

/-- A dimension-only bound when the number of distinct prime factors
is at most a fixed k. -/
theorem card_bound (hn : 2 ≤ n) (hq : 1 < q) (hk : q.primeFactors.card ≤ k) :
    C (Fin n) q ≤ upperFactor n * (1 + ((n - 2).factorial : ℝ) * k) :=
  card_bound_of (upper hn hq) hk

/-- This also applies to infinite families of moduli. -/
theorem bounded_family (hn : 2 ≤ n) (Q : Set ℕ) (hq : ∀ q ∈ Q, 1 < q)
    (hk : ∀ q ∈ Q, q.primeFactors.card ≤ k) : BddAbove (C (Fin n) '' Q) :=
  bounded_family_of Q hq hk (fun _ h => upper hn h)

/-- A logarithmic upper bound on the critical moment for each such modulus. -/
theorem moment_of_primeFactors (hn : 2 ≤ n) (hq : 1 < q) (hk : q.primeFactors.card ≤ k) :
    moment (Fin n) q ≤ FrobeniusMomentUpper.K n *
      (upperFactor n * (1 + ((n - 2).factorial : ℝ) * k)) * Real.log q :=
  FrobeniusMomentUpper.of_primeFactors hn hq (upperFactor_pos hn).le (upper hn hq) hk

end GrossCrossings.Directional.FrobeniusClassification
