import Mathlib.Data.Nat.Log

/-!
# Logarithmic bounds for moving one block

Increasing a positive integer by one increases its base-p logarithm by
at most one. The final estimate uses p times the logarithm bounded by
the integer itself.
-/

namespace GrossCrossings.Directional.LensLogMove31

private theorem log_increment {p c j : ℕ} (hp : 3 ≤ p) (hc : 0 < c) (hcj : c ≤ j) :
    Nat.log p j + c ≤ Nat.log p c + j := by
  induction j, hcj using Nat.le_induction with
  | base => exact le_rfl
  | succ n hcn ih =>
    have hs : n + 1 ≤ n * p := by
      have h := Nat.mul_le_mul_left n hp
      omega
    have hl := Nat.log_mono_right (b := p) hs
    rw [Nat.log_mul_base (by omega) (by omega)] at hl
    omega

/-- A shift by c followed by multiplication by p preserves the logarithmic bound. -/
theorem log_move {p j c j' b a s : ℕ} (hp : 3 ≤ p) (hj : 0 < j) (hc : c ≤ j)
    (hj' : 0 < j') (hpc : p * c ≤ j') (hb : 1 ≤ b)
    (ha : a ≤ s + b + Nat.log p j) :
    a ≤ (s + j - c) + (b - 1) + Nat.log p j' := by
  by_cases hz : c = 0
  · have hl := Nat.log_lt_self p hj.ne'
    omega
  have hinc := log_increment hp (by omega : 0 < c) hc
  have hl : Nat.log p c + 1 ≤ Nat.log p j' := by
    apply (Nat.le_log_iff_pow_le (by omega : 1 < p) hj'.ne').mpr
    rw [Nat.pow_succ']
    exact (Nat.mul_le_mul_left p (Nat.pow_log_le_self p hz)).trans hpc
  omega

/-- The two strict cutoffs, including the endpoint b = u. -/
theorem log_bounds {p a u L s b j h : ℕ}
    (hp : 3 ≤ p) (hu : (p - 1) * a + 1 ≤ p ^ u) (hL : L = a - u)
    (hs : 1 ≤ s) (hub : u ≤ b) (hbL : b ≤ L)
    (hj : 1 ≤ j) (hjL : j < (p - 1) * L)
    (ha : a ≤ s + b + Nat.log p j) (hh : h = 2 * (p - 1)) :
    h * L - 2 < (s * h - 1) + h * (b - 1) ∧
    (b = u → h * L - 2 < (s * h - 1) + 2 * j) := by
  have hm : 2 ≤ s * h := le_trans (show 2 ≤ h by omega) (Nat.le_mul_of_pos_left h hs)
  have hLt : (p - 1) * L ≤ (p - 1) * a :=
    Nat.mul_le_mul_left _ (by omega)
  have hlog : Nat.log p j < u := Nat.log_lt_of_lt_pow (by omega) (by omega)
  constructor
  · have ht := Nat.mul_le_mul_left h (show L ≤ s + (b - 1) by omega)
    rw [Nat.mul_add, Nat.mul_comm h s] at ht
    omega
  intro he
  have hsmall : (p - 1) * Nat.log p j ≤ j :=
    (Nat.mul_le_mul_right _ (Nat.sub_le p 1)).trans
      ((Nat.mul_le_pow (by omega : p ≠ 1) _).trans (Nat.pow_log_le_self p (by omega)))
  have hcost : h * Nat.log p j ≤ 2 * j := by
    rw [hh, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hsmall
  have ht := Nat.mul_le_mul_left h (show L ≤ s + Nat.log p j by omega)
  rw [Nat.mul_add, Nat.mul_comm h s] at ht
  omega

#print axioms log_move
#print axioms log_bounds

end GrossCrossings.Directional.LensLogMove31
