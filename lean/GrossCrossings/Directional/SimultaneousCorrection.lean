import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first odd correction for one weak contact

Two one-dimensional transverse moments and the exact simplification
of the correction bracket for the six branches.
-/

namespace GrossCrossings.Directional.SimultaneousCorrection

open MeasureTheory Filter Topology
noncomputable section

/-- The remaining radial budget on one normal line. -/
def budget (u z : ℝ) : ℝ := u - z ^ 2 / 2

theorem budget_deriv (u z : ℝ) : HasDerivAt (budget u) (-z) z := by
  have h := (((hasDerivAt_id' z).pow 2).div_const 2).const_sub u
  convert! h using 1
  norm_num

theorem first_moment (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ z in -Real.sqrt (2 * u)..0, z * budget u z ^ j) =
      -(u ^ (j+1)) / ((j:ℝ)+1) := by
  let F := fun z => -(budget u z ^ (j+1)) / ((j:ℝ)+1)
  have hd (z : ℝ) : HasDerivAt F (z * budget u z ^ j) z := by
    have h := ((budget_deriv u z).pow (j+1)).neg.div_const ((j:ℝ)+1)
    convert! h using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  have hz : budget u (-Real.sqrt (2 * u)) = 0 := by
    rw [budget, neg_sq, Real.sq_sqrt (by positivity)]
    ring
  have hc : Continuous (fun z => z * budget u z ^ j) := by unfold budget; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun z _ => hd z)
    (hc.intervalIntegrable _ _)]
  have h0 : budget u 0 = u := by simp [budget]
  simp only [F, hz, h0, zero_pow (Nat.succ_ne_zero j), neg_zero, zero_div, sub_zero]

theorem third_moment (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ z in -Real.sqrt (2 * u)..0, z ^ 3 * budget u z ^ j) =
      -2 * u ^ (j+2) / (((j:ℝ)+1) * ((j:ℝ)+2)) := by
  have heq : (fun z => z ^ 3 * budget u z ^ j) =
      (fun z => 2 * u * (z * budget u z ^ j) - 2 * (z * budget u z ^ (j+1))) := by
    funext z
    rw [pow_succ (budget u z) j]
    unfold budget
    ring
  have h1 : Continuous (fun z => 2 * u * (z * budget u z ^ j)) := by unfold budget; fun_prop
  have h2 : Continuous (fun z => 2 * (z * budget u z ^ (j+1))) := by unfold budget; fun_prop
  rw [heq, intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    first_moment j hu, first_moment (j+1) hu]
  rw [Nat.cast_add, Nat.cast_one, add_assoc (j:ℝ), one_add_one_eq_two]
  field_simp
  ring

/-- The bracket in (7), given the mean displacement and the two trace terms. -/
def bracket (r β α trCube trMixed : ℝ) : ℝ :=
  β / α - 2 * trCube / (3 * r) - trMixed / r

theorem four_bracket :
    bracket 6 (1/4) (Real.sqrt 3 / 2) (1 / Real.sqrt 3) (-Real.sqrt 3 / 2) =
      23 / (36 * Real.sqrt 3) := by
  unfold bracket
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith only [hs]

theorem four_positive {H K : ℝ} (hH : 0 < H) (hK : 0 < K) :
    0 < H / K * bracket 6 (1/4) (Real.sqrt 3 / 2) (1 / Real.sqrt 3) (-Real.sqrt 3 / 2) := by
  rw [four_bracket]
  positivity

end
end GrossCrossings.Directional.SimultaneousCorrection
