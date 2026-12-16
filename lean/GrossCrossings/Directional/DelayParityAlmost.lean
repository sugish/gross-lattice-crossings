import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed plane vector excludes at most one parameter

The target and the norm depend affinely on the integer parameter.
Their slopes are distinct by reduction modulo eight.
-/

namespace GrossCrossings.Directional.DelayCorrection

variable {r k b₀ d m L₀ a b D E u : ℤ}

private theorem square_mod_eight (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, x = 4 * y ∨ x = 4 * y + 1 ∨ x = 4 * y + 2 ∨ x = 4 * y + 3 :=
    ⟨x / 4, by omega⟩
  rcases hy with rfl | rfl | rfl | rfl <;> ring_nf <;> omega

/-- In particular the target slope cannot equal the slope of a vector norm. -/
theorem parity_nonsquare (hr : r % 2 = 1) (hk : k = r ^ 2) (hb : 3 * b₀ = 4 * k - 7) :
    b₀ % 8 = 7 ∧ ∀ b : ℤ, b ^ 2 ≠ b₀ := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, r = 2 * s + 1 := ⟨r / 2, by omega⟩
  have hk' : k = 4 * (s ^ 2 + s) + 1 := by rw [hk, hs]; ring
  have h : b₀ % 8 = 7 := by omega
  exact ⟨h, fun b => by have := square_mod_eight b; omega⟩

/-- Agreement with both targets forces the two parameters to coincide. -/
theorem parity_parameter_unique (hr : r % 2 = 1) (hk : k = r ^ 2) (hb : 3 * b₀ = 4 * k - 7)
    (hD : d * (a ^ 2 + a * b + b ^ 2) - 2 * m * a * b - D * b ^ 2 = L₀ - D * b₀)
    (hE : d * (a ^ 2 + a * b + b ^ 2) - 2 * m * a * b - E * b ^ 2 = L₀ - E * b₀) :
    D = E := by
  have he : (D - E) * (b ^ 2 - b₀) = 0 := by linarith only [hD, hE]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (sub_ne_zero.mpr ((parity_nonsquare hr hk hb).2 b)))

theorem parity_plane_norm (hu : 2 * u = d - 2 * m) (a b D : ℤ) :
    d * a ^ 2 + 2 * u * a * b + (d - D) * b ^ 2 =
      d * (a ^ 2 + a * b + b ^ 2) - 2 * m * a * b - D * b ^ 2 := by
  rw [hu]
  ring

end GrossCrossings.Directional.DelayCorrection
