import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The phase of the off-diagonal average

Pointwise real identities in §1 of `off-diagonal-v22.md`. The symmetric
matrix has rows `(a,u)` and `(u,b)`. There is no positivity assumption.
All identities concern the real exponent before applying `e(t)`.
-/

namespace GrossCrossings.Directional.ShiftStationary

noncomputable section

def det (a b u : ℝ) : ℝ := a * b - u ^ 2

/-- The quadratic form of the adjugate of C. -/
def adjForm (a b u x y : ℝ) : ℝ := b * x ^ 2 - 2 * u * x * y + a * y ^ 2

/-- The quadratic form of S = R C⁻¹. -/
def sForm (a b u R x y : ℝ) : ℝ := R * adjForm a b u x y / det a b u

def sgn (s : ℝ) : ℝ := if 0 < s then 1 else if s < 0 then -1 else 0

def lambda (a b u R U q s : ℝ) : ℝ :=
  |s| * R * U ^ 2 / (q * det a b u)

/-- Here H = U²/R. -/
def lambdaZero (R U q s : ℝ) : ℝ := |s| * (U ^ 2 / R) / q

/-- The phase in I(Um/(2q)), with coordinate vector (x,y). -/
def phase (a b u R U q s m n x y : ℝ) : ℝ :=
  sgn s * lambda a b u R U q s * (adjForm a b u x y / R) / 2 -
    (U * m / (2 * q) * x + U * n / (2 * q) * y)

def centered (a b u R U q s x y : ℝ) : ℝ :=
  sgn s * lambdaZero R U q s * sForm a b u R x y / 2

def dx (a u U s m n : ℝ) : ℝ := (a * m + u * n) / (2 * s * U)
def dy (b u U s m n : ℝ) : ℝ := (u * m + b * n) / (2 * s * U)

private theorem signed_abs (s : ℝ) : sgn s * |s| = s := by
  rcases lt_trichotomy s 0 with h | h | h
  · simp [sgn, h, not_lt.mpr h.le, abs_of_neg h]
  · subst s
    simp
  · simp [sgn, h, abs_of_pos h]

variable (a b u R U q s m n : ℝ)

/-- Completing the square without dropping the denominator q. -/
theorem complete_square (x y : ℝ) (hD : det a b u ≠ 0) (hR : R ≠ 0)
    (hU : U ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    phase a b u R U q s m n x y =
      centered a b u R U q s (x - dx a u U s m n) (y - dy b u U s m n) -
      (a * m ^ 2 + 2 * u * m * n + b * n ^ 2) / (8 * q * s) := by
  unfold phase centered lambda lambdaZero
  rw [← mul_div_assoc (sgn s) (|s| * R * U ^ 2), ← mul_assoc (sgn s),
    ← mul_assoc (sgn s), signed_abs, ← mul_div_assoc (sgn s) (|s| * (U ^ 2 / R)),
    ← mul_assoc (sgn s), signed_abs]
  unfold sForm dx dy adjForm
  field_simp
  unfold det
  ring

/-- Value of the original phase at the translation vector. -/
theorem stationary_value (hD : det a b u ≠ 0) (hR : R ≠ 0)
    (hU : U ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    phase a b u R U q s m n (dx a u U s m n) (dy b u U s m n) =
      -(a * m ^ 2 + 2 * u * m * n + b * n ^ 2) / (8 * q * s) := by
  rw [complete_square a b u R U q s m n _ _ hD hR hU hq hs]
  rw [neg_div]
  simp [centered, sForm, adjForm]

/-- Both values use their own determinant and translation vector.
The step on u = u₀ + qk has no remaining factor of q. -/
theorem stationary_step (hD : det a b u ≠ 0) (hD' : det a b (u + q) ≠ 0)
    (hR : R ≠ 0) (hU : U ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    phase a b (u + q) R U q s m n (dx a (u + q) U s m n) (dy b (u + q) U s m n) -
      phase a b u R U q s m n (dx a u U s m n) (dy b u U s m n) =
        -(m * n) / (4 * s) := by
  rw [stationary_value a b (u + q) R U q s m n hD' hR hU hq hs,
      stationary_value a b u R U q s m n hD hR hU hq hs]
  field_simp
  ring

end

end GrossCrossings.Directional.ShiftStationary
