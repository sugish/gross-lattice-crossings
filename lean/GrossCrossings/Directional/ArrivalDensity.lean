import GrossCrossings.Directional.ArrivalVolume
import GrossCrossings.Directional.ArrivalLog

/-!
# The logarithmic saving for boxed prime determinants

The odd squarefree reciprocal sum gives the logarithm lost by counting
all lattice points. No equidistribution of a sequence of lattices occurs
as a hypothesis.
-/
namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

theorem count_primes_log {Q L : ℕ} {B : Fin 6 → ℕ}
    (hB : ∀ i, L ≤ B i) (hQ : 126 ≤ Q) (hL : Q^5 ≤ L)
    (S : Finset ℕ) (a : Fin 6 → ℤ)
    (hp : ∀ p ∈ S, p.Prime ∧ Q < p)
    (hx : ∀ p ∈ S, ∃ x ∈ box B, value a x = 2*(p:ℤ)) :
    (S.card : ℝ) * Real.log ((Q:ℝ)+1) ≤ 6 * (box B).card := by
  have hj : Real.log ((Q:ℝ)+1) ≤ 3 * ∑ d ∈ Rule.support Q, 1 / (d:ℝ) :=
    log_le_squarefree_sum Q
  apply (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg S.card)).trans
  linarith only [count_primes hB hQ hL S a hp hx]

/-- The volume exponent seven follows from two differences on scale
δ² and three entries on scale δ. The constants include the sieve
cutoff, the logarithmic lower bound and the boundary error. -/
theorem count_window {L : ℕ} {B : Fin 6 → ℕ} {C T δ P : ℝ}
    (hL : 126^5 ≤ L) (hLP : (L:ℝ) ≤ P) (hP : P ≤ (L:ℝ)^30)
    (ht : T^3 = P) (hB : ∀ i, L ≤ B i)
    (hb : ∀ i, (B i : ℝ) ≤ radii C T δ i)
    (S : Finset ℕ) (a : Fin 6 → ℤ)
    (hp : ∀ p ∈ S, p.Prime ∧ P < p)
    (hx : ∀ p ∈ S, ∃ x ∈ box B, value a x = 2*(p:ℤ)) :
    (S.card : ℝ) * Real.log P ≤ 900 * C^6 * P^2 * δ^7 := by
  obtain ⟨Q,hQ,hq,hqP⟩ := choose_cutoff L hL hP
  have hQL := (Nat.le_self_pow (by decide : 5 ≠ 0) Q).trans hq
  have hlt : ∀ p ∈ S, p.Prime ∧ Q < p := by
    intro p h
    refine ⟨(hp p h).1, ?_⟩
    have h' : (Q:ℝ) ≤ L := by exact_mod_cast hQL
    exact_mod_cast h'.trans_lt (hLP.trans_lt (hp p h).2)
  have hP' : 0 < P := by
    apply lt_of_lt_of_le _ hLP
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 126^5) hL
  apply (mul_le_mul_of_nonneg_left (log_cutoff Q hP' hqP) (Nat.cast_nonneg S.card)).trans
  linarith only [count_primes_log hB hQ hq S a hlt hx, box_volume ht hb]

/-- Divide by a lower bound on the size of the prime population.
Here D absorbs the box and sieve constants. -/
theorem fraction {D δ P c : ℝ} {S U : Finset ℕ} (hc : 0 < c) (hP : 0 < P)
    (hU : c * P ≤ (U.card : ℝ) * Real.log P)
    (hS : (S.card : ℝ) * Real.log P ≤ D * P^2 * δ^7) :
    (S.card : ℝ) / U.card ≤ D / c * P * δ^7 := by
  have hU' : 0 < (U.card : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,zero_mul] at hU
    exact (mul_pos hc hP).not_ge hU
  rw [div_le_iff₀ hU']
  apply le_of_mul_le_mul_right _ (mul_pos hc hP)
  calc
    _ ≤ (S.card : ℝ) * (U.card * Real.log P) :=
      mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
    _ = ((S.card : ℝ) * Real.log P) * U.card := by ring
    _ ≤ (D * P^2 * δ^7) * U.card := mul_le_mul_of_nonneg_right hS hU'.le
    _ = _ := by field_simp

end
end GrossCrossings.Directional.Arrival
