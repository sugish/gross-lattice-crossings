import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log

/-! Integer parameters for the iterated vanishing estimate. -/

namespace GrossCrossings.Directional.LensTower31

variable {p a u : ℕ}

private theorem linear_lt_pow (hp : 3 ≤ p) (ha : 2 ≤ a) : (p - 1) * a + 1 < p ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right p hp
    rw [Nat.pow_two]
    omega
  | succ a _ ih =>
    have hpos : 1 ≤ p ^ a := Nat.pow_pos (by omega)
    have hmul := Nat.mul_le_mul_left (p - 1) hpos
    rw [Nat.mul_one] at hmul
    have he : p ^ a * p = (p - 1) * p ^ a + p ^ a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p),
        Nat.mul_comm]
    rw [Nat.pow_succ, he, Nat.mul_succ]
    omega

/-- The first power strictly above the linear threshold has exponent at most a. -/
theorem log_bounds (hp : 3 ≤ p) (ha : 2 ≤ a)
    (hu : u = Nat.log p ((p - 1) * a + 1) + 1) :
    u ≤ a ∧ (p - 1) * a + 1 < p ^ u := by
  subst u
  have hp1 : 1 < p := by omega
  exact ⟨(Nat.log_lt_iff_lt_pow hp1 (Nat.succ_ne_zero _)).mpr (linear_lt_pow hp ha),
    Nat.lt_pow_succ_log_self hp1 _⟩

/-- The last admissible triangular number and the first inadmissible one. -/
theorem exists_level (hu : 1 ≤ u) (hua : u ≤ a) :
    ∃ N : ℕ, u * ((N + 1) * (N + 2) / 2) ≤ a ∧ a < u * ((N + 2) * (N + 3) / 2) := by
  let P (N : ℕ) := u * ((N + 1) * (N + 2) / 2) ≤ a
  have h0 : P 0 := by simpa [P] using hua
  have hbound : ∀ N, P N → N ≤ a := by
    intro N hN
    have hprod := Nat.mul_le_mul_left (N + 1) (by omega : 2 ≤ N + 2)
    have hmul := Nat.mul_le_mul_right ((N + 1) * (N + 2) / 2) hu
    rw [Nat.one_mul] at hmul
    unfold P at hN
    omega
  refine ⟨Nat.findGreatest P a, Nat.findGreatest_spec (Nat.zero_le a) h0, ?_⟩
  apply Nat.lt_of_not_le
  intro h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (Nat.findGreatest P a))
    (hbound _ h) h

/-- Choose the logarithmic exponent and the maximal iteration level together. -/
theorem exists_tower (hp : 3 ≤ p) (ha : 2 ≤ a) :
    ∃ u N : ℕ, u = Nat.log p ((p - 1) * a + 1) + 1 ∧ 1 ≤ u ∧ u ≤ a ∧
      (p - 1) * a + 1 < p ^ u ∧
      u * ((N + 1) * (N + 2) / 2) ≤ a ∧ a < u * ((N + 2) * (N + 3) / 2) := by
  let u := Nat.log p ((p - 1) * a + 1) + 1
  have hu : 1 ≤ u := Nat.succ_pos _
  obtain ⟨hua, hpow⟩ := log_bounds hp ha (u := u) rfl
  obtain ⟨N, hlo, hhi⟩ := exists_level hu hua
  exact ⟨u, N, rfl, hu, hua, hpow, hlo, hhi⟩

#print axioms exists_tower

end GrossCrossings.Directional.LensTower31
