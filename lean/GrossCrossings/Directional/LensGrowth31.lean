import Mathlib.Data.Nat.Log

/-! # Growth estimates for the lens space dimensions

The linear lower bound on powers controls both the loss from the integer
logarithm and the residual dimension after division into equal blocks.
-/

namespace GrossCrossings.Directional.LensGrowth31

/-- Bernoulli's inequality for natural powers with positive base. -/
theorem linear_le_pow {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    1 + k * (p - 1) ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (p - 1) (show 1 ≤ p ^ k by omega)
    rw [Nat.one_mul] at h
    have he : p ^ k * (p - 1) + p ^ k = p ^ k * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    rw [Nat.succ_mul, Nat.pow_succ]
    omega

/-- The term indexed by `j` compensates for the loss of `log p j` blocks. -/
theorem gain {p a L j C : ℕ} (hp : 3 ≤ p) (ha : 2 * L ≤ a)
    (hc : C ≤ 1 + L * (p - 1)) (hj : 0 < j) (hjC : j < C) :
    0 < a - L - Nat.log p j ∧
      2 * C - 1 ≤ (a - L - Nat.log p j) * (2 * (p - 1)) - 1 + 2 * j := by
  have hlog : 1 + Nat.log p j * (p - 1) ≤ j :=
    (linear_le_pow (by omega : 1 ≤ p) _).trans (Nat.pow_log_le_self p hj.ne')
  have hlt : Nat.log p j < L := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.mul_le_mul_right (p - 1) h
    omega
  have hm := Nat.mul_le_mul_right (p - 1)
    (show L ≤ a - L - Nat.log p j + Nat.log p j by omega)
  rw [Nat.add_mul] at hm
  rw [Nat.mul_left_comm (a - L - Nat.log p j) 2 (p - 1)]
  omega

/-- The dimension inequalities also hold for any smaller admissible cutoff. -/
theorem dimensions_of_le {p a L C : ℕ} (hp : 3 ≤ p) (ha : 1 ≤ a)
    (hL : 2 * L ≤ a) (hC : C ≤ 1 + L * (p - 1)) :
    C < p ^ a ∧ C ≤ p ^ L ∧ p ^ L ≤ p ^ (a - L) ∧
      2 * p ^ a - C = p ^ L * (2 * p ^ (a - L) - 1) + (p ^ L - C) ∧
      2 * (2 * p ^ a - C) ≥ (2 * C - 2) + 3 := by
  have hp1 : 1 ≤ p := by omega
  have hq : C < p ^ a := by
    have hlt := Nat.mul_lt_mul_of_pos_right (show L < a by omega) (show 0 < p - 1 by omega)
    have hpow := linear_le_pow hp1 a
    omega
  have hr := hC.trans (linear_le_pow hp1 L)
  have he : p ^ L ≤ p ^ (a - L) := Nat.pow_le_pow_right hp1 (by omega)
  refine ⟨hq, hr, he, ?_, by omega⟩
  have hpos : 1 ≤ 2 * p ^ (a - L) := by
    have := linear_le_pow hp1 (a - L)
    omega
  have hm : p ^ L * (2 * p ^ (a - L) - 1) + p ^ L = 2 * p ^ a := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
      Nat.mul_left_comm, ← Nat.pow_add,
      Nat.add_sub_of_le (show L ≤ a by omega)]
  omega

/-- The balanced cutoff and the corresponding dimension decomposition. -/
theorem dimensions {p a : ℕ} (hp : 3 ≤ p) (ha : 1 ≤ a) :
    let L := a / 2
    let C := 1 + L * (p - 1)
    let q := p ^ a
    C < q ∧ C ≤ p ^ L ∧ p ^ L ≤ p ^ (a - L) ∧
      2 * q - C = p ^ L * (2 * p ^ (a - L) - 1) + (p ^ L - C) ∧
      2 * (2 * q - C) ≥ (2 * C - 2) + 3 :=
  dimensions_of_le (L := a / 2) hp ha (by omega) le_rfl

#print axioms gain
#print axioms dimensions

end GrossCrossings.Directional.LensGrowth31
