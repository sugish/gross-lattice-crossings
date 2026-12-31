import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Multiplicity

/-! The integer estimates in the Adams obstruction for a difference-equivariant map. -/

namespace GrossCrossings.Directional.LensAdams31

/-- Lifting the exponent gives the exact valuation, including at exponent index zero. -/
theorem adams_valuation {p a : ℕ} (hp : p.Prime) (hodd : Odd p) :
    padicValNat p ((p + 1) ^ (p ^ a) - 1) = a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ p + 1 - 1 := by simp
  have hndiv : ¬ p ∣ p + 1 := by
    intro h
    exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h))
  have h := padicValNat.pow_sub_pow hodd (show 1 < p + 1 from Nat.succ_lt_succ hp.pos)
    hdiv hndiv (pow_ne_zero a hp.ne_zero)
  simpa only [one_pow, Nat.add_sub_cancel, padicValNat.prime_pow,
    padicValNat.self hp.one_lt, Nat.add_comm 1 a] using h

private theorem linear_lt_power {p a : ℕ} (hp : 3 ≤ p) (ha : 2 ≤ a) :
    (p - 1) * (a + 1) < p ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right p hp
    rw [pow_two]
    omega
  | succ a ha ih =>
    have h : a + 1 + 1 ≤ (a + 1) * p := by
      have := Nat.mul_le_mul_left (a + 1) hp
      omega
    rw [pow_succ]
    refine (Nat.mul_le_mul_left (p - 1) h).trans_lt ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right ih (by omega)

/-- For an odd prime and index at least two the Adams valuation is too small. -/
theorem adams_bound {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : 2 ≤ a) :
    (p - 1) * padicValNat p ((p + 1) ^ (p ^ a) - 1) < p ^ a := by
  rw [adams_valuation hp hodd]
  apply linear_lt_power _ ha
  obtain ⟨k, hk⟩ := hodd
  have := hp.two_le
  omega

/-- Any nontrivial common divisor of the interior binomial coefficients is prime,
and the row index is a positive power of that same prime. -/
theorem prime_and_pow_of_dvd_choose {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n)
    (h : ∀ k : ℕ, 0 < k → k < n → N ∣ n.choose k) :
    N.Prime ∧ ∃ a : ℕ, 0 < a ∧ n = N ^ a := by
  have hd : N ∣ (Finset.Icc 1 (n - 1)).gcd n.choose := by
    refine Finset.dvd_gcd_iff.mpr fun k hk => ?_
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact h k hk₁ (by omega)
  have hpow : IsPrimePow n := by
    by_contra hc
    rw [Choose.gcd_choose_eq_one_of_not_isPrimePow hn hc] at hd
    have := Nat.eq_one_of_dvd_one hd
    omega
  rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hpow] at hd
  have hp := Nat.minFac_prime_iff.mpr hpow.ne_one
  have heq : N = n.minFac := ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
  rw [heq]
  obtain ⟨a, _, ha, he⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp hpow
  exact ⟨hp, a, ha, he⟩

end GrossCrossings.Directional.LensAdams31
