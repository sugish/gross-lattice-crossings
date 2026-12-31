import Mathlib.Data.Nat.Prime.Basic

/-! Factoring off a prime-power block and splitting the shifted degree. -/

namespace GrossCrossings.Directional.LensDivisor34

theorem blocks {p e N C q : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hdiv : p^e ∣ N)
    (hc : 2 ≤ C) (hq : N^(3*C) ∣ q) (hpos : 0 < q) :
    ∃ Q : ℕ, 0 < Q ∧ q = p^(e-1+C)*Q ∧ p^(e*(2*C)) ∣ Q := by
  have hex : e - 1 + C + e * (2 * C) ≤ e * (3 * C) := by
    have h₁ := Nat.mul_le_mul_left (e - 1) (show 1 ≤ C by omega)
    have h₂ := Nat.mul_le_mul_right C he
    rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at h₁
    rw [Nat.one_mul] at h₂
    rw [Nat.mul_left_comm e 2 C, Nat.mul_left_comm e 3 C]
    omega
  have hbig : p ^ (e * (3 * C)) ∣ q := by
    rw [Nat.pow_mul]
    exact (pow_dvd_pow_of_dvd hdiv _).trans hq
  have h := (Nat.pow_dvd_pow p hex).trans hbig
  rw [Nat.pow_add] at h
  obtain ⟨u, hu⟩ := h
  rw [Nat.mul_assoc] at hu
  refine ⟨_, ?_, hu, u, rfl⟩
  apply (Nat.mul_lt_mul_left (Nat.pow_pos hp.pos : 0 < p^(e-1+C))).mp
  rw [Nat.mul_zero, ← hu]
  exact hpos

theorem block_size {p e C : ℕ} (hp : p.Prime) : C ≤ p^(e-1+C) :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans ((Nat.pow_le_pow_left hp.two_le C).trans
    (Nat.pow_le_pow_right hp.pos (Nat.le_add_left _ _)))

theorem split_block {P Q C q : ℕ} (hP : C ≤ P) (hQ : 0 < Q) (hq : q = P * Q) :
    2*q-C = P*(2*Q-1)+(P-C) := by
  have h := Nat.mul_le_mul_left P (show 1 ≤ 2 * Q by omega)
  rw [Nat.mul_one, Nat.mul_left_comm P 2 Q] at h
  rw [hq, Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm P 2 Q]
  omega

#print axioms blocks
#print axioms block_size
#print axioms split_block

end GrossCrossings.Directional.LensDivisor34
