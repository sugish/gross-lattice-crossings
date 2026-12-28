import GrossCrossings.Directional.ArrivalMatrix

/-!
# Explicit short-side bound, counting distinct prime determinants

This also bounds an arbitrary family of primes each admitting a witness
in the box, without a uniqueness assumption on its representing matrix.
-/
namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

theorem reciprocal_mass (a : Fin 6 → ℤ) (Q : ℕ) :
    (∑ d ∈ Rule.support Q, 1 / (d : ℝ)) ≤ (matrixRule a).totalMass Q := by
  apply sum_le_sum
  intro d hd
  obtain ⟨_,hs,hp⟩ := Rule.support_spec hd
  calc
    _ = ∏ p ∈ d.primeFactors, 1 / (p : ℝ) := by
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hs]
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun p h => (odds_bounds p (hp p h)).1

theorem unit_mass (a : Fin 6 → ℤ) {Q : ℕ} (hQ : 1 ≤ Q) :
    1 ≤ (matrixRule a).totalMass Q := by
  have he : 1 ∈ Rule.support Q := by simp [Rule.support,hQ]
  apply le_trans _ (reciprocal_mass a Q)
  have h := single_le_sum (s := Rule.support Q) (f := fun d : ℕ => 1 / (d:ℝ))
    (fun _ _ => by positivity) he
  simpa using h

theorem sieve_side {Q L : ℕ} {B : Fin 6 → ℕ}
    (hB : ∀ i, L ≤ B i) (hQ : 126 ≤ Q) (hL : Q^5 ≤ L)
    {A : Finset (Fin 6 → ℕ)} (ha : A ⊆ box B) (a : Fin 6 → ℤ)
    (hx : ∀ x ∈ A, ∃ P : ℕ, P.Prime ∧ Q < P ∧ value a x = 2*(P:ℤ)) :
    (A.card : ℝ) * (matrixRule a).totalMass Q ≤ (box B).card * 2 := by
  have hQ' : 1 ≤ Q := by omega
  have hL' : 0 < L := (pow_pos hQ' 5).trans_le hL
  have hQ2 : Q^2 ≤ L := (Nat.pow_le_pow_right hQ' (by decide : 2 ≤ 5)).trans hL
  have hj := unit_mass a hQ'
  have he : 126 * (Q:ℝ)^4 / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hL' : 0 < (L : ℝ))]
    exact_mod_cast (Nat.mul_le_mul_right (Q^4) hQ).trans
      ((show Q * Q^4 = Q^5 by ring).le.trans hL)
  have h := matrix_sieve_sq hL' hB hQ2 ha a hx
  have h' := mul_le_mul_of_nonneg_left (he.trans hj) (Nat.cast_nonneg (α := ℝ) (box B).card)
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hj)
  linarith only [h,h']

/-- Counting primes, not witnesses. Two distinct primes cannot use the
same witness because the determinant fixes twice the prime. -/
theorem count_primes {Q L : ℕ} {B : Fin 6 → ℕ}
    (hB : ∀ i, L ≤ B i) (hQ : 126 ≤ Q) (hL : Q^5 ≤ L)
    (S : Finset ℕ) (a : Fin 6 → ℤ)
    (hp : ∀ p ∈ S, p.Prime ∧ Q < p)
    (hx : ∀ p ∈ S, ∃ x ∈ box B, value a x = 2*(p:ℤ)) :
    (S.card : ℝ) * (∑ d ∈ Rule.support Q, 1 / (d:ℝ)) ≤ (box B).card * 2 := by
  classical
  choose! w hw hv using hx
  have hinj : Set.InjOn w (S : Set ℕ) := by
    intro p hp' q hq' he
    have h := hv p hp'
    rw [he, hv q hq'] at h
    omega
  have ha : S.image w ⊆ box B := by
    intro x xmem
    obtain ⟨p, h, rfl⟩ := mem_image.mp xmem
    exact hw p h
  have hs : ∀ x ∈ S.image w, ∃ P : ℕ, P.Prime ∧ Q < P ∧ value a x = 2 * (P:ℤ) := by
    intro x xmem
    obtain ⟨p, h, rfl⟩ := mem_image.mp xmem
    exact ⟨p, (hp p h).1, (hp p h).2, hv p h⟩
  have h := sieve_side hB hQ hL ha a hs
  rw [card_image_of_injOn hinj] at h
  exact (mul_le_mul_of_nonneg_left (reciprocal_mass a Q) (Nat.cast_nonneg _)).trans h

end
end GrossCrossings.Directional.Arrival
