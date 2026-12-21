import GrossCrossings.Directional.FrobeniusBandSupport

/-!
# Consequences of a two-sided comparison with prime bands

The transfer results below use only the indicated inequalities. The
normalization by 1 + P makes the upper coefficient nonnegative, so its
sign needs no separate hypothesis.
-/

namespace GrossCrossings.Directional.FrobeniusFamilies

open FrobeniusWitness FrobeniusBandWeak UniqueFactorizationMonoid

variable {n q k : ℕ} {U L : ℝ}

private theorem factor_nonneg
    (hu : C (Fin n) q ≤ U * (1 + P (n - 2) q)) : 0 ≤ U := by
  have hc : 0 ≤ C (Fin n) q := le_trans (by unfold weak; positivity)
    (weak_le_C (Fin n) q zero_lt_one)
  have hp : 0 < 1 + P (n - 2) q := add_pos_of_pos_of_nonneg zero_lt_one (P_nonneg _ _)
  by_contra! h
  exact (mul_neg_of_neg_of_pos h hp).not_ge (hc.trans hu)

/-- Compare two moduli in the direction of the prime-band inequality. -/
theorem transfer {m : ℕ} (hu : C (Fin n) q ≤ U * (1 + P (n - 2) q))
    (hl : 1 + P (n - 2) m ≤ L * C (Fin n) m) (h : P (n - 2) q ≤ P (n - 2) m) :
    C (Fin n) q ≤ U * L * C (Fin n) m := by
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left ((add_le_add_right h 1).trans hl)
    (factor_nonneg hu))

/-- The two weak tails differ by at most the product of the comparison
constants, in either direction. -/
theorem radical_compare_of (hq : 1 < q)
    (upper : ∀ m : ℕ, 1 < m → C (Fin n) m ≤ U * (1 + P (n - 2) m))
    (lower : ∀ m : ℕ, 1 < m → 1 + P (n - 2) m ≤ L * C (Fin n) m) :
    C (Fin n) q ≤ U * L * C (Fin n) (radical q) ∧
    C (Fin n) (radical q) ≤ U * L * C (Fin n) q := by
  have hr := Nat.one_lt_radical_iff.mpr hq
  exact ⟨transfer (upper q hq) (lower _ hr) (P_radical _ _).symm.le,
    transfer (upper _ hr) (lower q hq) (P_radical _ _).le⟩

/-- An explicit bound for each modulus with at most k distinct prime divisors. -/
theorem card_bound_of (hu : C (Fin n) q ≤ U * (1 + P (n - 2) q))
    (hk : q.primeFactors.card ≤ k) :
    C (Fin n) q ≤ U * (1 + ((n - 2).factorial : ℝ) * k) := by
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg hu)
  apply add_le_add_right
  exact (P_le_factorial_mul_card _ _).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity))

/-- The family need not be finite. No restriction is placed on prime powers. -/
theorem bounded_family_of (Q : Set ℕ) (hq : ∀ q ∈ Q, 1 < q)
    (hk : ∀ q ∈ Q, q.primeFactors.card ≤ k)
    (upper : ∀ m : ℕ, 1 < m → C (Fin n) m ≤ U * (1 + P (n - 2) m)) :
    BddAbove (C (Fin n) '' Q) := by
  refine ⟨U * (1 + ((n - 2).factorial : ℝ) * k), ?_⟩
  rintro _ ⟨q, h, rfl⟩
  exact card_bound_of (upper q (hq q h)) (hk q h)

end GrossCrossings.Directional.FrobeniusFamilies
