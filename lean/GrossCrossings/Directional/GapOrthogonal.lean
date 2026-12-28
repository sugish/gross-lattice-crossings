import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

/-!
# Orthogonality on a possibly singular congruence fibre

We transpose the two summations without dividing by the multiplier.
The modulus may be one and either side may have an empty fibre.
-/

namespace GrossCrossings.Directional.GapOrthogonal

open Finset AddChar ZMod

variable {d : ℕ} [NeZero d]

/-- Multiply the constrained character sum by the order of the group,
then write the congruence indicator as a complete character sum. -/
theorem expand (g e A : ZMod d) :
    (d : ℂ) * (∑ u ∈ univ.filter (fun u => g * u = e), stdAddChar (A * u)) =
      ∑ u : ZMod d, ∑ t : ZMod d, stdAddChar (A * u + t * (e - g * u)) := by
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [AddChar.map_add_eq_mul, ← mul_sum]
  rw [sum_mulShift (e - g * u) (isPrimitive_stdAddChar d), ZMod.card]
  by_cases h : g * u = e
  · rw [if_pos h, h, sub_self, if_pos rfl, mul_comm]
  · rw [if_neg h, if_neg (sub_ne_zero.mpr (Ne.symm h)), Nat.cast_zero, mul_zero, mul_zero]

/-- Exact transpose identity, including nonunit and zero multipliers. -/
theorem transpose (g e A : ZMod d) :
    (∑ u ∈ univ.filter (fun u => g * u = e), stdAddChar (A * u)) =
    ∑ t ∈ univ.filter (fun t => g * t = A), stdAddChar (t * e) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply mul_left_cancel₀ hd
  simp_rw [mul_comm _ e]
  rw [expand, expand, sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  congr 1
  ring

/-- The transpose identity applied to an arbitrary complex weight
on the right-hand side of the original congruence. -/
theorem weighted (g A : ZMod d) (a : ZMod d → ℂ) :
    (∑ e : ZMod d, a e *
      ∑ u ∈ univ.filter (fun u => g * u = e), stdAddChar (A * u)) =
    ∑ t ∈ univ.filter (fun t => g * t = A),
      ∑ e : ZMod d, a e * stdAddChar (t * e) := by
  simp_rw [transpose, mul_sum]
  rw [sum_comm]

end GrossCrossings.Directional.GapOrthogonal
