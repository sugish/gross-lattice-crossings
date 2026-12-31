import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic

/-! # Remainder bounds from one large base-`p` digit -/

namespace GrossCrossings.Directional.LensRemainder35

/-- A digit in the upper half provides a margin of at least `p ^ b` when the
remainder modulo `p ^ (b + 1)` is doubled. -/
theorem remainder {p b C q : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : C ≤ p ^ b) (hd : (p + 1) / 2 ≤ (q / p ^ b) % p) :
    0 < q % p ^ (b + 1) ∧ q < p ^ (b + 1) * (q / p ^ (b + 1) + 1) ∧
      p ^ (b + 1) * (2 * (q / p ^ (b + 1) + 1) - 1) ≤ 2 * q - C := by
  let P := p ^ (b + 1)
  have hP : 0 < P := Nat.pow_pos hp.pos
  have hdiv : q % P / p ^ b = (q / p ^ b) % p := by
    rw [show P = p ^ b * p from pow_succ p b, Nat.mod_mul_right_div_self]
  have h2 : p + 1 ≤ 2 * ((q / p ^ b) % p) := by
    obtain ⟨j, hj⟩ := ho
    omega
  have hrem : P + p ^ b ≤ 2 * (q % P) := by
    have hm := Nat.mul_le_mul_left (p ^ b) h2
    rw [Nat.mul_add, Nat.mul_one, ← pow_succ, Nat.mul_left_comm (p ^ b) 2, ← hdiv] at hm
    exact hm.trans (Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _))
  have he := Nat.mod_add_div q P
  have hlt := Nat.mod_lt q hP
  change 0 < q % P ∧ q < P * (q / P + 1) ∧ P * (2 * (q / P + 1) - 1) ≤ 2 * q - C
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [show 2 * (q / P + 1) - 1 = 2 * (q / P) + 1 by omega,
      Nat.mul_add, Nat.mul_one, Nat.mul_left_comm P 2]
    omega

#print axioms remainder

end GrossCrossings.Directional.LensRemainder35
