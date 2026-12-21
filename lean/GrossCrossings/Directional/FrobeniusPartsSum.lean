import GrossCrossings.Directional.FrobeniusParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three logarithmic contributions, including at t = 0

The first occurrence of a prime dividing the gcd is counted in precisely
one of X1 and X3. X2 uses natural subtraction to keep a missing prime
at multiplicity zero. No restriction on the real threshold is needed.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusParts

private theorem log_factor_nonneg {q p : ℕ} (hp : p ∈ q.primeFactors) :
    0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)

theorem X1_nonneg (q : ℕ) (A : ℝ) (t : ℕ) : 0 ≤ X1 q A t := by
  apply sum_nonneg
  intro p hp
  exact ite_nonneg (log_factor_nonneg hp) le_rfl

theorem X2_nonneg (q t : ℕ) : 0 ≤ X2 q t := by
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (Nat.cast_nonneg _) (log_factor_nonneg hp)

theorem X3_nonneg (q : ℕ) (A : ℝ) (t : ℕ) : 0 ≤ X3 q A t := by
  apply sum_nonneg
  intro p hp
  exact ite_nonneg (log_factor_nonneg hp) le_rfl

private theorem log_factorization {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have h : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    have h' : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn.ne'
    exact_mod_cast h'
  calc
    Real.log (n : ℝ) = Real.log (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) :=
      congrArg Real.log h.symm
    _ = _ := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem parts_sum {q : ℕ} (hq : 0 < q) (A : ℝ) (t : ℕ) :
    X1 q A t + X2 q t + X3 q A t = Real.log (Nat.gcd q t : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left t hq
  let g := Nat.gcd q t
  have hsub : g.primeFactors ⊆ q.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_left q t) hq.ne'
  have hzero : ∀ p ∈ q.primeFactors, p ∉ g.primeFactors →
      (g.factorization p : ℝ) * Real.log p = 0 := by
    intro p hp hn
    have hm : ¬ p ∣ g := fun hd =>
      hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hg.ne'⟩)
    simp only [Nat.factorization_eq_zero_of_not_dvd hm, Nat.cast_zero, zero_mul]
  rw [log_factorization hg, sum_subset hsub hzero, X1, X2, X3, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hd : p ∣ t
  · have hmem : p ∈ (Nat.gcd q t).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd, hg.ne'⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
    rw [Nat.cast_sub (Nat.pos_of_ne_zero hmem), Nat.cast_one]
    rcases le_or_gt (Real.log p) A with ha | ha
    · simp only [hd, ha, not_lt.mpr ha, true_and, if_true, if_false, g]
      ring
    · simp only [hd, ha, not_le.mpr ha, true_and, if_true, if_false, g]
      ring
  · have hnd : ¬ p ∣ Nat.gcd q t := fun h => hd (h.trans (Nat.gcd_dvd_right q t))
    simp [hd, g, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- The thresholds for the three tail estimates in Section 5. -/
theorem large_log_cases {q : ℕ} (hq : 0 < q) (A : ℝ) {t : ℕ} {u : ℝ}
    (h : u ≤ Real.log (Nat.gcd q t : ℝ)) :
    u/3 ≤ X1 q A t ∨ u/3 ≤ X2 q t ∨ u/3 ≤ X3 q A t := by
  rw [← parts_sum hq A t] at h
  by_cases h₁ : u/3 ≤ X1 q A t
  · exact Or.inl h₁
  by_cases h₂ : u/3 ≤ X2 q t
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (by linarith))

end GrossCrossings.Directional.FrobeniusParts
