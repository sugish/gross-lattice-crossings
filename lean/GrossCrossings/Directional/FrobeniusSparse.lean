import GrossCrossings.Directional.FrobeniusClassification
import GrossCrossings.Directional.FrobeniusMomentUpper

/-!
# Sparse prime bands

A bound on the number of distinct prime divisors in each individual
band suffices. The total number of prime divisors may grow.
-/

namespace GrossCrossings.Directional.FrobeniusSparse

open Finset FrobeniusPrimeBand FrobeniusBandWeak FrobeniusClassification
  FrobeniusWitness FrobeniusMoments

variable {q B n : ℕ}

def Sparse (q B : ℕ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → (band q (Real.exp u)).card ≤ B

def Separated (q : ℕ) : Prop :=
  ∀ p ∈ q.primeFactors, ∀ l ∈ q.primeFactors, p < l → p ^ 2 ≤ l

/-- Every summand in a band contributes at most r! to the weighted sum. -/
theorem P_le (r : ℕ) (hs : Sparse q B) : P r q ≤ (r.factorial : ℝ) * B := by
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨u, hu, rfl⟩
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hpow := Real.pow_div_factorial_le_exp u (zero_le_one.trans hu) r
  simp only [M, mul_sum]
  calc
    _ ≤ ∑ _p ∈ band q (Real.exp u), (r.factorial : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have he : Real.exp u ≤ p := (mem_filter.mp hp).2.1
      rw [← mul_div_assoc, mul_one, div_le_iff₀ ((Real.exp_pos u).trans_le he), mul_comm]
      exact (div_le_iff₀ hfact).mp (hpow.trans he)
    _ = (r.factorial : ℝ) * (band q (Real.exp u)).card := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (r.factorial : ℝ) * B :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs u hu)) hfact.le

/-- The weak tail bound depends only on n and the per-band count. -/
theorem C_le (hn : 2 ≤ n) (hq : 1 < q) (hs : Sparse q B) :
    C (Fin n) q ≤ upperFactor n * (1 + ((n - 2).factorial : ℝ) * B) :=
  (upper hn hq).trans (mul_le_mul_of_nonneg_left (add_le_add_right (P_le _ hs) _)
    (upperFactor_pos hn).le)

theorem moment_le (hn : 2 ≤ n) (hq : 1 < q) (hs : Sparse q B) :
    moment (Fin n) q ≤ FrobeniusMomentUpper.K n *
      (upperFactor n * (1 + ((n - 2).factorial : ℝ) * B)) * Real.log q :=
  FrobeniusMomentUpper.of_C (by omega) hq (C_le hn hq hs)

/-- If x ≤ p < l and p² ≤ l, the upper endpoint x² excludes l,
including the boundary case x² = l. -/
theorem at_most_one (hs : Separated q) {x : ℝ} (hx : 0 ≤ x) :
    (band q x).card ≤ 1 := by
  have no_pair (p l : ℕ) (hp : p ∈ band q x) (hl : l ∈ band q x) (hlt : p < l) : False := by
    obtain ⟨hpq, hxp, _⟩ := mem_filter.mp hp
    obtain ⟨hlq, _, hlx⟩ := mem_filter.mp hl
    have hsq : (p : ℝ) ^ 2 ≤ l := by exact_mod_cast hs p hpq l hlq hlt
    exact hlx.not_ge ((pow_le_pow_left₀ hx hxp 2).trans hsq)
  apply card_le_one.mpr
  intro p hp l hl
  exact le_antisymm (le_of_not_gt (no_pair l p hl hp)) (le_of_not_gt (no_pair p l hp hl))

theorem sparse_one (hs : Separated q) : Sparse q 1 :=
  fun u _ => at_most_one hs (Real.exp_pos u).le

/-- Uniform estimates with no total prime-count parameter. -/
theorem separated_bounds (hn : 2 ≤ n) (hq : 1 < q) (hs : Separated q) :
    C (Fin n) q ≤ upperFactor n * (1 + ((n - 2).factorial : ℝ)) ∧
    moment (Fin n) q ≤ FrobeniusMomentUpper.K n *
      (upperFactor n * (1 + ((n - 2).factorial : ℝ))) * Real.log q := by
  simpa only [Nat.cast_one, mul_one] using
    And.intro (C_le hn hq (sparse_one hs)) (moment_le hn hq (sparse_one hs))

end GrossCrossings.Directional.FrobeniusSparse
