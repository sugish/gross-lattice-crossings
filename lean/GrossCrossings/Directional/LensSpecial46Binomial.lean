import GrossCrossings.Directional.LensSylow39
import GrossCrossings.Directional.LensData46
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units

/-! # Valuation of a reflected negative-binomial coefficient

For a prime power Q, the coefficient B_R of z^(Q-R) in (1-z)^(-Q)
has valuation A-v_p(R) whenever 1 ≤ R < Q. This also works at p = 2.
-/

namespace GrossCrossings.Directional.LensSpecial46

variable {p A : ℕ}

section
variable {R : ℕ}

theorem reflected_val (hp : p.Prime) (hr : 0 < R) (hR : R < p ^ A) :
    padicValNat p (p ^ A - R) = padicValNat p R := by
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p R < A := by
    by_contra! h
    exact hR.not_ge (Nat.le_of_dvd hr ((padicValNat_dvd_iff_le hr.ne').mpr h))
  have he (j : ℕ) (hj : j ≤ A) :
      j ≤ padicValNat p (p ^ A - R) ↔ j ≤ padicValNat p R := by
    rw [← padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hR).ne',
        ← padicValNat_dvd_iff_le hr.ne']
    exact Nat.dvd_sub_iff_right hR.le (pow_dvd_pow p hj)
  have h₁ := he _ hv.le
  have h₂ := he (padicValNat p R + 1) hv
  omega

theorem binomial_val (hp : p.Prime) (hr : 0 < R) (hR : R < p ^ A) :
    padicValNat p ((2 * p ^ A - R - 1).choose (p ^ A - R)) + padicValNat p R = A := by
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p (p ^ A - 1 + 1) = A := by
    rw [Nat.sub_add_cancel (show 1 ≤ p ^ A by omega), padicValNat.prime_pow]
  have he := LensSylow39.shifted_val (m := p ^ A - 1) hp (Nat.sub_pos_of_lt hR)
    (by rw [hv]; exact Nat.sub_le _ _)
  rw [hv, reflected_val hp hr hR] at he
  rw [Nat.choose_symm_of_eq_add (show 2 * p ^ A - R - 1 = p ^ A - R + (p ^ A - 1) by omega),
      show 2 * p ^ A - R - 1 = (p ^ A - 1) + (p ^ A - R) by omega]
  exact he

end

open LensData46 Finset

variable {h i j s e r : ℕ}

theorem B_dvd_iff (hp : p.Prime) (hr : 0 < r) (hR : r < p ^ A) :
    ((p : ℤ)^e ∣ (B (p^A) r : ℤ)) ↔ e + padicValNat p r ≤ A := by
  let : Fact p.Prime := ⟨hp⟩
  have h := binomial_val hp hr hR
  rw [B, ← Nat.cast_pow, Int.natCast_dvd_natCast,
      padicValNat_dvd_iff_le (Nat.choose_ne_zero (by omega))]
  omega

theorem B_dvd (hp : p.Prime) (hr : 0 < r) (hR : r < p ^ h) (hA : e + h ≤ A + 1)
    (hA' : h ≤ A) : (p : ℤ)^e ∣ (B (p^A) r : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p r < h := by
    by_contra! h'
    exact hR.not_ge (Nat.le_of_dvd hr ((padicValNat_dvd_iff_le hr.ne').mpr h'))
  apply (B_dvd_iff hp hr (hR.trans_le (Nat.pow_le_pow_right hp.pos hA'))).mpr
  omega

theorem R_bounds (p i : ℕ) (hj : j ≤ t p i) : 0 < R p i j ∧ R p i j ≤ i+1 := by
  have ht : (p-1)*t p i ≤ i := by
    apply le_trans _ (Nat.mul_div_le i (p-1))
    exact Nat.mul_le_mul_left _ (show t p i ≤ i / (p-1) from (Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have := Nat.mul_le_mul_left (p-1) hj
  unfold R
  omega

theorem R_last (p i : ℕ) : R p i (t p i) = i + 1 := by
  have ht : (p-1)*t p i ≤ i := by
    apply le_trans _ (Nat.mul_div_le i (p-1))
    exact Nat.mul_le_mul_left _ (show t p i ≤ i / (p-1) from (Nat.sub_le _ _).trans (Nat.sub_le _ _))
  unfold R
  omega

theorem C_dvd (hp : p.Prime) (hi : i + 1 < p ^ h) (hA : e + h ≤ A + 1)
    (hA' : h ≤ A) : (p : ℤ)^e ∣ C p A i := by
  unfold C
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨h₁,h₂⟩ := R_bounds p i (Nat.le_of_lt_succ (mem_range.mp hj))
  exact dvd_mul_of_dvd_right (B_dvd hp h₁ (h₂.trans_lt hi) hA hA') _

/-- The last term uniquely survives at the reflected power of p. -/
theorem C_exact (hp : p.Prime) (hs : 0 < s) (hi : i + 1 = p ^ h) :
    ¬(p : ℤ) ^ (s + 1) ∣ C p (s+h) i := by
  let : Fact p.Prime := ⟨hp⟩
  have hR : p^h < p^(s+h) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hh : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [C, sum_range_succ, R_last, hi, Nat.choose_self, Nat.cast_one, mul_one]
  have hlast : ¬(p : ℤ) ^ (s+1) ∣ (-1:ℤ) ^ (t p i) * (B (p^(s+h)) (p^h) : ℤ) := by
    rw [IsUnit.dvd_mul_left (isUnit_one.neg.pow _),
        B_dvd_iff hp (pow_pos hp.pos _) hR, padicValNat.prime_pow]
    omega
  intro hd
  apply hlast
  apply (dvd_add_right _).mp hd
  apply Finset.dvd_sum
  intro j hj
  have hj' := mem_range.mp hj
  have h₁ := (R_bounds p i hj'.le).1
  have h₂ : R p i j < p^h := by
    rw [← hi, ← R_last p i]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj' hh) _
  exact dvd_mul_of_dvd_right (B_dvd hp h₁ h₂ (by omega) (by omega)) _

#print axioms binomial_val
#print axioms C_exact

end GrossCrossings.Directional.LensSpecial46
