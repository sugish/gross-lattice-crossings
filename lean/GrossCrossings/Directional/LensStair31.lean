import Mathlib.Tactic.Ring

/-! # Successive drops of scaled triangular numbers

The first drop starts at an arbitrary height `a`. Every later drop is
determined by the number of remaining steps.
-/

namespace GrossCrossings.Directional.LensStair31

def L (u N i : ℕ) : ℕ := u * ((N - i) * (N - i + 1) / 2)

def Lprev (a u N i : ℕ) : ℕ := if i = 0 then a else L u N (i - 1)

def d (a u N i : ℕ) : ℕ := Lprev a u N i - L u N i

theorem tri_step (u k : ℕ) :
    u * ((k + 1) * (k + 2) / 2) = u * (k * (k + 1) / 2) + u * (k + 1) := by
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  have hdiv : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by omega
  rw [hdiv, Nat.mul_add]

@[simp] theorem L_end (u N : ℕ) : L u N N = 0 := by simp [L]

@[simp] theorem d_zero (a u N : ℕ) : d a u N 0 = a - L u N 0 := by simp [d, Lprev]

theorem L_step (u N i : ℕ) : L u N i = L u N (i + 1) + u * (N - i) := by
  by_cases hi : i < N
  · unfold L
    rw [show N - i = N - (i + 1) + 1 by omega]
    exact tri_step u (N - (i + 1))
  · have h₀ : N - i = 0 := by omega
    have h₁ : N - (i + 1) = 0 := by omega
    simp [L, h₀, h₁]

theorem d_succ (a u N i : ℕ) : d a u N (i + 1) = u * (N - i) := by
  simp only [d, Lprev, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [L_step u N i, Nat.add_sub_cancel_left]

variable {a u N i : ℕ}

theorem first_ge (ha : u * ((N + 1) * (N + 2) / 2) ≤ a) :
    u * (N + 1) ≤ a - L u N 0 := by
  rw [tri_step] at ha
  simp only [L, Nat.sub_zero]
  omega

/-- The first drop may have extra slack. Subsequent drops decrease by `u`. -/
theorem d_drop (ha : u * ((N + 1) * (N + 2) / 2) ≤ a) (hi : i < N) :
    d a u N i ≥ d a u N (i + 1) + u := by
  rw [d_succ]
  cases i with
  | zero =>
    rw [d_zero, Nat.sub_zero, ← Nat.mul_succ]
    exact first_ge ha
  | succ i =>
    rw [d_succ, ← Nat.mul_succ, show (N - i.succ).succ = N - i by omega]

/-- If the next triangular threshold exceeds `a`, the first drop is
strictly less than the sum of two successive triangular increments. -/
theorem first_lt (htop : a < u * ((N + 2) * (N + 3) / 2)) :
    a - L u N 0 < u * (2 * N + 3) := by
  have h : u * ((N + 2) * (N + 3) / 2) = L u N 0 + u * (2 * N + 3) := by
    calc
      _ = u * ((N + 1) * (N + 2) / 2) + u * (N + 2) := tri_step u (N + 1)
      _ = _ := by
        rw [tri_step]
        simp only [L, Nat.sub_zero]
        ring
  have hu : 0 < u := by
    cases u with
    | zero => simp at htop
    | succ u => exact Nat.succ_pos u
  have hpos := Nat.mul_pos hu (show 0 < 2 * N + 3 by omega)
  omega

theorem first_le (htop : a < u * ((N + 2) * (N + 3) / 2)) :
    a - L u N 0 ≤ u * (2 * N + 3) :=
  (first_lt htop).le

#print axioms d_drop
#print axioms L_end
#print axioms first_le

end GrossCrossings.Directional.LensStair31
