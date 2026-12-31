import GrossCrossings.Directional.LensPrime31

namespace GrossCrossings.Directional.LensDigits37

/-- Appending one digit whose double is less than the base preserves
nondivisibility of the central binomial coefficient. -/
theorem block {p t : ℕ} (hp : p.Prime) (ht : ¬ p ∣ (2 * t).choose t)
    (j : ℕ) (hj : 2 * j < p) :
    ¬ p ∣ (2 * (p * t + j)).choose (p * t + j) := by
  let : Fact p.Prime := ⟨hp⟩
  have hj' : j < p := by omega
  have hlow : ¬ p ∣ (2 * j).choose j := by
    intro h
    have hf : p ∣ (2 * j).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega), Nat.mul_assoc]
      exact dvd_mul_of_dvd_left h _
    exact hj.not_ge (hp.dvd_factorial.mp hf)
  have hsplit : 2 * (p * t + j) = 2 * j + p * (2 * t) := by
    rw [Nat.mul_add, Nat.mul_left_comm 2 p, Nat.add_comm]
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 * (p * t + j)) (k := p * t + j)
  rw [hsplit, Nat.add_comm (p * t) j, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj', Nat.add_mul_div_left _ _ hp.pos,
    Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
    Nat.zero_add, Nat.zero_add] at hl
  intro hd
  rw [hsplit, Nat.add_comm (p * t) j] at hd
  exact (hp.dvd_mul.mp ((hl.dvd_iff dvd_rfl).mp hd)).elim hlow ht

/-- For a positive exponent, the two unit digits occupy distinct positions. -/
theorem pow_add_one {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 1 ≤ a) :
    ¬ p ∣ (2 * (p ^ a + 1)).choose (p ^ a + 1) := by
  have h3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := ho
    have := hp.two_le
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  rw [pow_succ']
  exact block hp (LensPrime31.not_dvd_choose_pow hp h3 d) 1 (by omega)

#print axioms block
#print axioms pow_add_one

end GrossCrossings.Directional.LensDigits37
