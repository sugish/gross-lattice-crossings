import Mathlib.Data.Nat.Prime.Basic

/-! Dimension and carry inequalities for the cellular construction. -/

namespace GrossCrossings.Directional.LensCellDims36

/-- The power grows at least as fast as the linear character bound. -/
private theorem linear_le_pow {p : ℕ} (hp : p.Prime) (b : ℕ) :
    b * (p - 1) + 1 ≤ p ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : p - 1 ≤ p ^ b * (p - 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p - 1)
        (show 1 ≤ p ^ b from Nat.pow_pos hp.pos)
    have hstep : p ^ (b + 1) = p ^ b + p ^ b * (p - 1) := by
      rw [Nat.pow_succ, Nat.mul_sub, Nat.mul_one]
      have hle := Nat.mul_le_mul_left (p ^ b) hp.pos
      rw [Nat.mul_one] at hle
      omega
    rw [Nat.succ_mul, hstep]
    omega

structure Bounds (p b c C P a Q q w d m t K : ℕ) : Prop where
  c_le : c ≤ P
  C_pos : 0 < C
  P_ge : C + 1 ≤ P
  P_pos : 0 < P
  Q_pos : 0 < Q
  Q_ge : w + 2 ≤ Q
  Q_gt : w + 2 < Q
  q_eq : q = P * Q
  q_gt : P < q
  b_le_a : b ≤ a
  t_pos : 0 < t
  K_pos : 0 < K
  d_le_m : d ≤ m
  m_le : m ≤ 2 * d - 2
  td_eq : t * d + d = 4 * q
  split : 2 * K = t * d + 2 * (P - C)
  rem_lt : 2 * (P - C) < d
  rem_pos : 0 < 2 * (P - C)
  width : 4 * q - 2 = 2 * K + w
  stable : 4 * q - 2 + 2 < 2 * (2 * K)
  carry : w + 2 ≤ a - b
  carry_eq : w + 2 = a - b
  Q_pow : Q = p ^ (w + 2)

theorem dims {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    let c := 1 + b * (p - 1)
    let C := c - 1
    let P := p ^ b
    let a := 2 * C + b
    let Q := p ^ (a - b)
    let q := p ^ a
    let w := 2 * C - 2
    let d := 2 * P
    let m := d + w + 1
    let t := 2 * Q - 1
    let K := 2 * q - C
    Bounds p b c C P a Q q w d m t K := by
  intro c C P a Q q w d m t K
  have hp2 := hp.two_le
  have hC : C = b * (p - 1) := Nat.add_sub_cancel_left _ _
  have hCpos : 0 < C := by
    rw [hC]
    exact Nat.mul_pos hb (by omega)
  have hP : C + 1 ≤ P := by
    rw [hC]
    exact linear_le_pow hp b
  have hba : b ≤ a := Nat.le_add_left _ _
  have hw : w + 2 = a - b := by omega
  have hQ : w + 2 < Q := by
    rw [hw]
    exact Nat.lt_pow_self hp.one_lt
  have hq : q = P * Q := by
    unfold q P Q
    rw [← Nat.pow_add, Nat.add_sub_of_le hba]
  have hqp : P < q := by
    rw [hq]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left
      (show 1 < Q by omega) (show 0 < P by omega)
  have htd : t * d + d = 4 * q := by
    rw [← Nat.succ_mul, show t.succ = 2 * Q by omega, show d = 2 * P from rfl,
      hq, mul_mul_mul_comm, Nat.mul_comm Q P, show (2 : ℕ) * 2 = 4 from rfl]
  have hpow : Q = p ^ (w + 2) := by rw [hw]
  exact {
    c_le := by omega
    C_pos := hCpos
    P_ge := hP
    P_pos := by omega
    Q_pos := by omega
    Q_ge := hQ.le
    Q_gt := hQ
    q_eq := hq
    q_gt := hqp
    b_le_a := hba
    t_pos := by omega
    K_pos := by omega
    d_le_m := by omega
    m_le := by omega
    td_eq := htd
    split := by omega
    rem_lt := by omega
    rem_pos := by omega
    width := by omega
    stable := by omega
    carry := hw.le
    carry_eq := hw
    Q_pow := hpow
  }

#print axioms dims

end GrossCrossings.Directional.LensCellDims36
