import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! # Vanishing of the positive terms after raising to a large power

Section 3 of the direct BP argument works in any commutative semiring.
Only divisibility by the prescribed power of p is needed of the exponent.
No cancellation in the quotient and no assumption on its characteristic
are used.
-/

namespace GrossCrossings.Directional.LensPower49

variable {p L Q M j a : ℕ}

/-- The identity j · binom(M,j) = M · binom(M−1,j−1)
loses at most the valuation of j. -/
theorem choose_dvd (hp : p.Prime) (hM : p^L ∣ M) (hj : 0 < j)
    (ha : a + padicValNat p j ≤ L) : p^a ∣ M.choose j := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hle : j ≤ M
  · have hm : 0 < M := hj.trans_le hle
    have he := Nat.add_one_mul_choose_eq (M-1) (j-1)
    rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hj] at he
    have hd : p^L ∣ M.choose j * j := he ▸ dvd_mul_of_dvd_left hM _
    have hne := Nat.choose_ne_zero hle
    have hv := (padicValNat_dvd_iff_le (mul_ne_zero hne hj.ne')).mp hd
    rw [padicValNat.mul hne hj.ne'] at hv
    apply (padicValNat_dvd_iff_le hne).mpr
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero _

theorem choose_dvd_sub (hp : p.Prime) (hM : p^L ∣ M) (hL : Q-1 ≤ L) (hj : 0 < j) :
    p^(Q-j) ∣ M.choose j := by
  by_cases h : Q ≤ j
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact one_dvd _
  have hlt : padicValNat p j < j :=
    (padicValNat_le_nat_log j).trans_lt (Nat.log_lt_self p hj.ne')
  exact choose_dvd hp hM hj (by omega)

variable {R : Type*} [CommSemiring R] {x y z C : R}

private theorem kill (hQ : x^Q = 0) (hpx : x^2 ∣ (p : R)*x) (k : ℕ)
    (hj : 0 < j) (h : Q ≤ k+j) : (p : R)^k*x^j = 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, one_mul]
    exact pow_eq_zero_of_le (by omega) hQ
  | succ k ih =>
    obtain ⟨D,hD⟩ := hpx
    have hs : (p : R)*x^j = x^(j+1)*D := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [pow_succ' x n, ← mul_assoc, hD, show n.succ+1 = 2+n by omega, pow_add]
      ac_rfl
    rw [pow_succ, mul_assoc, hs, ← mul_assoc, ih (Nat.succ_pos j) (by omega), zero_mul]

/-- One multiplication by p gains one power of x once j is positive. -/
theorem annihilate (hQ : x^Q = 0) (hpx : x^2 ∣ (p : R)*x) (hj : 0 < j) :
    (p : R)^(Q-j)*x^j = 0 := kill hQ hpx _ hj (by omega)

/-- All terms except j=0 in the binomial expansion vanish. -/
theorem power_eq_of_dvd (hp : p.Prime) (hM : p^L ∣ M) (hL : Q-1 ≤ L)
    (hQ : x^Q = 0) (hpx : x^2 ∣ (p : R)*x) (hz : z = y+x*C) : z^M = y^M := by
  rw [hz, add_comm, add_pow, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  intro j _ hj
  have hj' := Nat.pos_of_ne_zero hj
  obtain ⟨u,hu⟩ := choose_dvd_sub hp hM hL hj'
  rw [hu, Nat.cast_mul, Nat.cast_pow, mul_pow]
  have swap (a b c d e : R) : a*b*c*(d*e) = d*a*(b*c*e) := by ac_rfl
  calc
    _ = (p : R)^(Q-j)*x^j * (C^j*y^(M-j)*(u : R)) := swap _ _ _ _ _
    _ = 0 := by rw [annihilate hQ hpx hj', zero_mul]

theorem power_eq (hp : p.Prime) (hL : Q-1 ≤ L)
    (hQ : x^Q = 0) (hpx : x^2 ∣ (p : R)*x) (hz : z = y+x*C) : z^(p^L) = y^(p^L) :=
  power_eq_of_dvd hp (dvd_refl _) hL hQ hpx hz

#print axioms choose_dvd
#print axioms annihilate
#print axioms power_eq_of_dvd
#print axioms power_eq

end GrossCrossings.Directional.LensPower49
