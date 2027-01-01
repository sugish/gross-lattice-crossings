import Mathlib.Data.Nat.Basic

/-! Dimension bounds for the two-factor charts with one time coordinate.
The extra parameter fits at every exponent from two on. At exponent one
the unrestricted coordinate count is exactly the target dimension. -/

namespace GrossCrossings.Directional.LensRoom44

variable {p b : ℕ}

theorem growth (hp : 3 ≤ p) (hb : 2 ≤ b) : b * (p-1) + 2 ≤ p ^ b := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [Nat.pow_succ, Nat.pow_one]
    have h := Nat.mul_le_mul_right p (show 2 ≤ p by omega)
    omega
  | succ i _ ih =>
    have hv : 1 ≤ p ^ i := by omega
    have h : p ^ i + (p-1) ≤ p ^ i * p := by
      have hmul := Nat.mul_le_mul_left (p-1) hv
      rw [Nat.mul_one, Nat.mul_comm (p-1)] at hmul
      calc
        _ ≤ p ^ i + p ^ i * (p-1) := Nat.add_le_add_left hmul _
        _ = p ^ i * p := by
          rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega)]
    rw [Nat.succ_mul, Nat.pow_succ]
    omega

theorem room (hp : 3 ≤ p) (hb : 2 ≤ b) :
    let c := b * (p-1)
    let P := p ^ b
    let m := 2*P + 2*c - 1
    let q := p ^ (2*c+b)
    m + 3 < 4*P ∧ m < 2*q := by
  intro c P m q
  have hg : c + 2 ≤ P := growth hp hb
  have hc : 0 < c := Nat.mul_pos (by omega) (by omega)
  have hq : P * 2 ≤ q := by
    calc
      P * 2 ≤ P * p := Nat.mul_le_mul_left P (by omega)
      _ = p ^ (b+1) := (Nat.pow_succ p b).symm
      _ ≤ q := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : b+1 ≤ 2*c+b)
  unfold m
  omega

theorem boundary (hp : 3 ≤ p) :
    let c := 1 * (p-1)
    let P := p ^ 1
    let m := 2*P + 2*c - 1
    m + 3 = 4*P ∧ m + 2 < 4*P := by
  simp only [Nat.pow_one, Nat.one_mul]
  omega

/-- All positive indices of the stride sequence meet the strict inequality. -/
theorem tail {j : ℕ} (hp : 3 ≤ p) (hj : 1 ≤ j) :
    let b := 1 + p ^ 2 * j
    let c := b * (p-1)
    let P := p ^ b
    let m := 2*P + 2*c - 1
    let q := p ^ (2*c+b)
    m + 3 < 4*P ∧ m < 2*q := by
  have h : 0 < p ^ 2 * j := Nat.mul_pos (Nat.pow_pos (by omega)) hj
  exact room hp (b := 1 + p ^ 2 * j) (by omega)

#print axioms tail
#print axioms room
#print axioms boundary

end GrossCrossings.Directional.LensRoom44
