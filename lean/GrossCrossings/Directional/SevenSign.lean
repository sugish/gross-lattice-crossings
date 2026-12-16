import GrossCrossings.Directional.PlaneBound
import Mathlib.Data.Nat.Prime.Int

/-!
# The gap after index six

At any odd prime index the two glue coordinates have a simultaneous sign.
This rules out a common marked plane of determinant 28p in inequivalent
adjugate lattices. Both marked bases are assumed to extend to full bases.
-/
open Matrix
namespace GrossCrossings.Directional

private theorem scalar_sign {k x z : ℤ} (hk : Prime k) (h : k ∣ x^2-z^2) :
    k ∣ z-x ∨ k ∣ z+x := by
  apply hk.dvd_or_dvd
  rw [show (z-x)*(z+x) = -(x^2-z^2) by ring]
  exact dvd_neg.mpr h

private theorem pair_sign {k x y z w : ℤ} (hk : Prime k)
    (hx : k ∣ x^2-z^2) (hy : k ∣ y^2-w^2) (hxy : k ∣ x*y-z*w) :
    (k ∣ z-x ∧ k ∣ w-y) ∨ (k ∣ z+x ∧ k ∣ w+y) := by
  by_cases h : k ∣ x
  · have hz : k ∣ z := hk.dvd_of_dvd_pow (show k ∣ z^2 by
      rw [show z^2 = x*x - (x^2-z^2) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h x) hx)
    rcases scalar_sign hk hy with hy' | hy'
    · exact Or.inl ⟨dvd_sub hz h,hy'⟩
    · exact Or.inr ⟨dvd_add hz h,hy'⟩
  rcases scalar_sign hk hx with hs | hs
  · refine Or.inl ⟨hs,?_⟩
    have hm : k ∣ x*(w-y) := by
      rw [show x*(w-y) = -((x*y-z*w)+(z-x)*w) by ring]
      exact dvd_neg.mpr (dvd_add hxy (dvd_mul_of_dvd_left hs w))
    exact (hk.dvd_or_dvd hm).resolve_left h
  · refine Or.inr ⟨hs,?_⟩
    have hm : k ∣ x*(w+y) := by
      rw [show x*(w+y) = (x*y-z*w)+(z+x)*w by ring]
      exact dvd_add hxy (dvd_mul_of_dvd_left hs w)
    exact (hk.dvd_or_dvd hm).resolve_left h

private theorem both_even {k x z : ℤ} (hx : 4*k ∣ x^2-z^2) :
    2 ∣ z-x ∧ 2 ∣ z+x := by
  have h2 : (2 : ℤ) ∣ 4*k := ⟨2*k,by ring⟩
  rcases scalar_sign Int.prime_two (h2.trans hx) with h | h <;> omega

private theorem restore_two {k a : ℤ} (hodd : ¬ 2 ∣ k) (h : k ∣ a) (he : 2 ∣ a) :
    2*k ∣ a := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨c,hc⟩ := (Int.prime_two.dvd_or_dvd he).resolve_left hodd
  exact ⟨c, by rw [hc]; ring⟩

/-- The product congruence forces the same sign at k. The square
congruences supply the extra factor of two for either sign. -/
theorem odd_prime_sign {k x y : ℤ} (hk : Prime k) (hodd : ¬ 2 ∣ k) : SignRule k x y := by
  intro z w hx hy hxy
  have h4 : k ∣ 4*k := dvd_mul_left k 4
  have h2 : k ∣ 2*k := dvd_mul_left k 2
  rcases pair_sign hk (h4.trans hx) (h4.trans hy) (h2.trans hxy) with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨restore_two hodd a (both_even hx).1, restore_two hodd b (both_even hy).1⟩
  · exact Or.inr ⟨restore_two hodd a (both_even hx).2, restore_two hodd b (both_even hy).2⟩

theorem gram_congruent_seven {a b c x y A B C z w : ℤ}
    (h : markedGram (polar 7 a b c x y) = markedGram (polar 7 A B C z w)) :
    ∃ Q : Mat, Q.det = 1 ∧
      (polar 7 A B C z w).adjugate = Qᵀ * (polar 7 a b c x y).adjugate * Q :=
  gram_of_sign (by decide) (odd_prime_sign (Int.prime_ofNat_iff.mpr (by decide)) (by decide)) h

/-- The marked plane has determinant exactly 24p or at least 32p. -/
theorem plane_gap {p k l a b c x y A B C z w : ℤ}
    (hp : 0 < p) (hodd : ¬ 2 ∣ p)
    (hM : (polar k a b c x y).det = 2*p)
    (hN : (polar l A B C z w).det = 2*p)
    (h : markedGram (polar k a b c x y) = markedGram (polar l A B C z w))
    (hpos : 0 < area (polar k a b c x y))
    (hne : ¬ ∃ Q : Mat, Q.det = 1 ∧
       (polar l A B C z w).adjugate = Qᵀ * (polar k a b c x y).adjugate * Q) :
    area (polar k a b c x y) = 24*p ∨ 32*p ≤ area (polar k a b c x y) := by
  have hmin := plane_bound hp hodd hM hN h hpos hne
  have he := marked_area_eq h
  rw [area_polar, area_polar, hM, hN] at he
  have hkl : k = l := by
    have he' := mul_right_cancel₀ (show 2*p ≠ 0 by omega) he
    omega
  subst l
  have h7 : k ≠ 7 := by
    rintro rfl
    exact hne (gram_congruent_seven h)
  rw [area_polar, hM] at hmin ⊢
  have h6 : 6 ≤ k := by
    by_contra! hs
    linarith only [hmin, mul_lt_mul_of_pos_right hs hp]
  rcases show k = 6 ∨ 8 ≤ k by omega with h6' | h8
  · left
    rw [h6']
    ring
  · right
    linarith only [mul_le_mul_of_nonneg_right h8 hp.le]

end GrossCrossings.Directional
