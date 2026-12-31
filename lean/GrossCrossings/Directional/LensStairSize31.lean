import GrossCrossings.Directional.LensStair31

/-! # A quadratic bound for the first drop

Keep one factor of the first drop in the estimate. Its lower bound then
absorbs the linear term from the preceding triangular number.
-/

namespace GrossCrossings.Directional.LensStairSize31

open LensStair31

private theorem twice_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := tri_step 1 k
    simp only [Nat.one_mul] at ht
    change 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2)
    rw [ht, Nat.mul_add, ih]
    ring

variable {a u N : ℕ}

/-- The first drop is strictly smaller than the square root of `8 * u * a`. -/
theorem first_sq_lt (ha : u * ((N + 1) * (N + 2) / 2) ≤ a)
    (htop : a < u * ((N + 2) * (N + 3) / 2)) :
    (a - L u N 0) ^ 2 < 8 * u * a := by
  let D := a - L u N 0
  have hu : 0 < u := by
    cases u with
    | zero => simp at htop
    | succ u => exact Nat.succ_pos u
  have hd : u * N + u ≤ D := by
    simpa only [Nat.mul_succ] using first_ge ha
  have hlt : D < u * (2 * N + 3) := first_lt htop
  have hsum : L u N 0 + D = a := by
    unfold D
    omega
  have hL : 2 * L u N 0 = u * (N * (N + 1)) := by
    simp only [L, Nat.sub_zero]
    rw [Nat.mul_left_comm, twice_tri]
  calc
    D ^ 2 = D * D := sq _
    _ < u * (2 * N + 3) * D := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    _ = 2 * N * u * D + 3 * u * D := by ring
    _ ≤ 2 * N * u * (u * (2 * N + 3)) + 3 * u * D :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hlt.le) _
    _ = 4 * u * (2 * L u N 0) + 2 * u * (u * N) + 3 * u * D := by
      rw [hL]
      ring
    _ ≤ 4 * u * (2 * L u N 0) + 2 * u * D + 6 * u * D := by
      have := Nat.mul_le_mul_left (2 * u) (show u * N ≤ D by omega)
      rw [show 6 * u * D = 3 * u * D + 3 * u * D by ring]
      omega
    _ = 8 * u * (L u N 0 + D) := by ring
    _ = 8 * u * a := by rw [hsum]

theorem first_sq_le (ha : u * ((N + 1) * (N + 2) / 2) ≤ a)
    (htop : a < u * ((N + 2) * (N + 3) / 2)) :
    (a - L u N 0) ^ 2 ≤ 18 * u * a :=
  (first_sq_lt ha htop).le.trans
    (Nat.mul_le_mul_right a (Nat.mul_le_mul_right u (by decide : 8 ≤ 18)))

#print axioms first_sq_lt
#print axioms first_sq_le

end GrossCrossings.Directional.LensStairSize31
