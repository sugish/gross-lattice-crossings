import GrossCrossings.Directional.SevenSign
import Mathlib.Algebra.Prime.Lemmas

/-!
# Marked planes of prime power index

Dividing the two square roots' sum and difference by two treats
the prime 2 on the same footing as the odd primes. The determinant
identity supplies a glue coordinate prime to the base prime.
-/

open Matrix
namespace GrossCrossings.Directional

private theorem even_pair {k x z : ℤ} (h : 4*k ∣ x^2-z^2) :
    2 ∣ z-x ∧ 2 ∣ z+x := by
  have he : (2 : ℤ) ∣ x^2-z^2 := (show (2 : ℤ) ∣ 4*k from ⟨2*k, by ring⟩).trans h
  rw [show x^2-z^2 = (x-z)*(z+x) by ring] at he
  rcases Int.prime_two.dvd_or_dvd he with h' | h' <;> omega

/-- If q does not divide x, then the half-sum and half-difference
cannot both be divisible by q. Their product is divisible by q^j. -/
private theorem power_scalar {q x z : ℤ} {j : ℕ} (hq : Prime q)
    (hunit : ¬ q ∣ x) (hx : 4*q^j ∣ x^2-z^2) :
    2*q^j ∣ z-x ∨ 2*q^j ∣ z+x := by
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := even_pair hx
  have hab : q^j ∣ A*B := by
    obtain ⟨u,hu⟩ := hx
    have h : (z-x)*(z+x) = (2*A)*(2*B) := by rw [hA,hB]
    exact ⟨-u, by linarith only [h,hu]⟩
  rw [hA,hB]
  by_cases ha : q ∣ A
  · have hb : ¬ q ∣ B := by
      intro hb
      exact hunit (show q ∣ x by rw [show x = B-A by omega]; exact dvd_sub hb ha)
    exact Or.inl (mul_dvd_mul_left 2 (hq.pow_dvd_of_dvd_mul_right j hb hab))
  · exact Or.inr (mul_dvd_mul_left 2 (hq.pow_dvd_of_dvd_mul_left j ha hab))

private theorem power_cancel {q x d : ℤ} {j : ℕ} (hq : Prime q)
    (hunit : ¬ q ∣ x) (he : 2 ∣ d) (h : 2*q^j ∣ x*d) : 2*q^j ∣ d := by
  obtain ⟨u,rfl⟩ := he
  rw [mul_left_comm x 2 u] at h
  have h' := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h
  exact mul_dvd_mul_left 2 (hq.pow_dvd_of_dvd_mul_left j hunit h')

private theorem first_unit {q x y : ℤ} {j : ℕ} (hq : Prime q) (hunit : ¬ q ∣ x) :
    SignRule (q^j) x y := by
  intro z w hx hy hxy
  rcases power_scalar hq hunit hx with h | h
  · refine Or.inl ⟨h,power_cancel hq hunit (even_pair hy).1 ?_⟩
    rw [show x*(w-y) = -((x*y-z*w)+(z-x)*w) by ring]
    exact dvd_neg.mpr (dvd_add hxy (dvd_mul_of_dvd_left h w))
  · refine Or.inr ⟨h,power_cancel hq hunit (even_pair hy).2 ?_⟩
    rw [show x*(w+y) = (x*y-z*w)+(z+x)*w by ring]
    exact dvd_add hxy (dvd_mul_of_dvd_left h w)

theorem prime_power_sign {q x y : ℤ} {j : ℕ} (hq : Prime q)
    (hunit : ¬ (q ∣ x ∧ q ∣ y)) : SignRule (q^j) x y := by
  intro z w hz hw hzw
  by_cases hx : q ∣ x
  · have hy : ¬ q ∣ y := fun h => hunit ⟨hx,h⟩
    rw [mul_comm x y,mul_comm z w] at hzw
    rcases first_unit hq hy hw hz hzw with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · exact first_unit hq hx hz hw hzw

/-- A common factor of both glue entries and the index divides p. -/
theorem glue_primitive {p k q a b c x y : ℤ}
    (hM : (polar k a b c x y).det = 2*p) (hk : q ∣ k) (hp : ¬ q ∣ p) :
    ¬ (q ∣ x ∧ q ∣ y) := by
  obtain ⟨r,rfl⟩ := hk
  rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  apply hp
  simp only [polar, det_fin_three, Matrix.of_apply, Matrix.cons_val] at hM
  exact ⟨4*a*c*r+b*q*u*v-a*q*v^2-c*q*u^2-r*b^2, by linarith only [hM]⟩

theorem gram_congruent_power {p q k a b c x y A B C z w : ℤ} {j : ℕ}
    (hq : Prime q) (hj : j ≠ 0) (he : k = q^j) (hk : 1 ≤ k) (hp : ¬ q ∣ p)
    (hM : (polar k a b c x y).det = 2*p)
    (h : markedGram (polar k a b c x y) = markedGram (polar k A B C z w)) :
    ∃ Q : Mat, Q.det = 1 ∧
      (polar k A B C z w).adjugate = Qᵀ * (polar k a b c x y).adjugate * Q := by
  subst k
  exact gram_of_sign hk (prime_power_sign hq (glue_primitive hM (dvd_pow_self q hj) hp)) h

/-- With p coprime to 6 the next possible index after six is at least ten. -/
theorem plane_power_gap {p k l a b c x y A B C z w : ℤ}
    (hp : 0 < p) (hodd : ¬ 2 ∣ p) (hthree : ¬ 3 ∣ p)
    (hM : (polar k a b c x y).det = 2*p)
    (hN : (polar l A B C z w).det = 2*p)
    (h : markedGram (polar k a b c x y) = markedGram (polar l A B C z w))
    (hpos : 0 < area (polar k a b c x y))
    (hne : ¬ ∃ Q : Mat, Q.det = 1 ∧
       (polar l A B C z w).adjugate = Qᵀ * (polar k a b c x y).adjugate * Q) :
    area (polar k a b c x y) = 24*p ∨ 40*p ≤ area (polar k a b c x y) := by
  rcases plane_gap hp hodd hM hN h hpos hne with h6 | hmin
  · exact Or.inl h6
  right
  have he := marked_area_eq h
  rw [area_polar, area_polar, hM, hN] at he
  have hkl : k = l := by
    have he' := mul_right_cancel₀ (show 2*p ≠ 0 by omega) he
    omega
  subst l
  rw [area_polar,hM] at hmin ⊢
  have h8 : 8 ≤ k := by
    by_contra! hs
    linarith only [hmin, mul_lt_mul_of_pos_right hs hp]
  rcases show k = 8 ∨ k = 9 ∨ 10 ≤ k by omega with rfl | rfl | h10
  · exact (hne (gram_congruent_power Int.prime_two (by decide : (3:ℕ) ≠ 0)
      (by decide) (by decide) hodd hM h)).elim
  · exact (hne (gram_congruent_power Int.prime_three (by decide : (2:ℕ) ≠ 0)
      (by decide) (by decide) hthree hM h)).elim
  · linarith only [mul_le_mul_of_nonneg_right h10 hp.le]

end GrossCrossings.Directional
