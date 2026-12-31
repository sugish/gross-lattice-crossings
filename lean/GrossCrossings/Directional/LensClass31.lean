import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Arithmetic classification of the endpoint valuation inequalities. -/

namespace GrossCrossings.Directional.LensClass31

private theorem strict_power {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) :
    1 + a * (p - 1) < p ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right p hp
    rw [pow_two]
    omega
  | succ a _ ih =>
    have hpos : 1 ≤ p ^ a := Nat.pow_pos (by omega)
    have hmul := Nat.mul_le_mul_right (p - 1) hpos
    rw [one_mul] at hmul
    have he : p ^ a * p = p ^ a * (p - 1) + p ^ a := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [pow_succ, he, Nat.add_mul, one_mul]
    omega

/-- The endpoint inequality at a single prime forces the dimension index to be that prime. -/
theorem eq_prime_of_endpoint_at {n p : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (h : 1 + (n - 2) / (p - 1) ≤ padicValNat p n) : n = p := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hdiv : p ^ padicValNat p n ∣ n :=
    (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mpr le_rfl
  have hl := Nat.le_of_dvd (by omega : 0 < n) hdiv
  have hu : n - 2 < padicValNat p n * (p - 1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < p - 1)).mp (by omega)
  have ha : padicValNat p n = 1 := by
    have hpos : 1 ≤ padicValNat p n := (Nat.le_add_right _ _).trans h
    by_contra hc
    have := strict_power hp2 (by omega : 2 ≤ padicValNat p n)
    omega
  rw [ha, pow_one] at hl
  rw [ha, one_mul] at hu
  omega

/-- The endpoint classification holds for every modulus greater than one,
including even moduli. -/
theorem endpoint_iff {N n : ℕ} (hN : 1 < N) (hn : 2 ≤ n) :
    (∀ p : ℕ, p.Prime → p ∣ N →
      padicValNat p N + (n - 2) / (p - 1) ≤ padicValNat p n) ↔
    n = N ∧ N.Prime := by
  constructor
  · intro h
    have hN0 : N ≠ 0 := by omega
    have hd : N ∣ n := by
      refine (Nat.factorization_prime_le_iff_dvd hN0 (by omega : n ≠ 0)).mp ?_
      intro p hp
      by_cases hpd : p ∣ N
      · rw [Nat.factorization_def N hp, Nat.factorization_def n hp]
        exact (Nat.le_add_right _ _).trans (h p hp hpd)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    let : Fact p.Prime := ⟨hp⟩
    have hval : 1 ≤ padicValNat p N := one_le_padicValNat_of_dvd hN0 hpd
    have hnp := eq_prime_of_endpoint_at hp hn
      ((Nat.add_le_add_right hval _).trans (h p hp hpd))
    have hprime : n.Prime := hnp.symm ▸ hp
    have hEq := ((Nat.dvd_prime hprime).mp hd).resolve_left (by omega)
    exact ⟨hEq.symm, hEq.symm ▸ hprime⟩
  · rintro ⟨rfl, hprime⟩ p hp hpd
    have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hpd
    subst p
    rw [Nat.div_eq_of_lt (by omega : n - 2 < n - 1), Nat.add_zero]

end GrossCrossings.Directional.LensClass31
