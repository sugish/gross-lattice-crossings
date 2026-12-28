import Mathlib.Data.Nat.Factorization.Basic

/-! # Splitting off an odd-exponent prime power from a nonsquare -/

namespace GrossCrossings.Directional.ReturnFactor

theorem exists_prime_odd_power {d : ℕ} (hd : ¬ IsSquare d) :
    ∃ q m r : ℕ, q.Prime ∧ d = q^(2*m+1)*r ∧ (q^(2*m+1)).Coprime r := by
  have hd0 : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  have hex : ∃ q ∈ d.primeFactors, d.factorization q % 2 = 1 := by
    by_contra h
    apply hd
    refine ⟨∏ q ∈ d.primeFactors, q ^ (d.factorization q / 2), ?_⟩
    rw [← sq, ← Finset.prod_pow]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
    apply Finset.prod_congr rfl
    intro q hq
    have he : d.factorization q % 2 ≠ 1 := fun he => h ⟨q, hq, he⟩
    rw [← pow_mul, show d.factorization q / 2 * 2 = d.factorization q by omega]
  obtain ⟨q, hq, ho⟩ := hex
  have hp := Nat.prime_of_mem_primeFactors hq
  refine ⟨q, d.factorization q / 2, d / q ^ d.factorization q, hp, ?_⟩
  rw [show 2 * (d.factorization q / 2) + 1 = d.factorization q by omega]
  exact ⟨(Nat.ordProj_mul_ordCompl_eq_self d q).symm, (Nat.coprime_ordCompl hp hd0).pow_left _⟩

end GrossCrossings.Directional.ReturnFactor
