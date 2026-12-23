import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Short lines, planes and flags in dimension three

Here Z denotes the zeta(3) factor. For a line generator of length s,
u is the coordinate parallel to it of a reduced lift of the second
generator. The flag counts all such lifts in the ball. For the plane
count we require that the second vector be at least as long as the first.

These identities evaluate the integrals after the primitive-frame mean
formula, the reduction to the stated slices and the angular normalization
are given. They do not assert the lattice mean formula itself.
-/

namespace GrossCrossings.Directional.ThreeShortLines

open MeasureTheory Real

noncomputable section

/-- Expected number of short unoriented primitive lines, as a radial integral. -/
def lines (t Z : ℝ) : ℝ :=
  2 * π / Z * ∫ s in (0 : ℝ)..t, s ^ 2

/-- A primitive line inside a short plane, with unrestricted second length
up to t and with the lift reduced along the line. -/
def flags (t Z : ℝ) : ℝ :=
  6 / Z * ∫ s in (0 : ℝ)..t, s ^ 2 *
    ∫ u in (-(s / 2))..(s / 2), t ^ 2 - u ^ 2

/-- The same slice with the smaller disk removed. -/
def planes (t Z : ℝ) : ℝ :=
  6 / Z * ∫ s in (0 : ℝ)..t, s ^ 2 *
    ∫ u in (-(s / 2))..(s / 2), (t ^ 2 - u ^ 2) - (s ^ 2 - u ^ 2)

private theorem outer (t a b : ℝ) :
    (∫ s in (0 : ℝ)..t, a * s ^ 3 - b * s ^ 5) =
      a * (t ^ 4 / 4) - b * (t ^ 6 / 6) := by
  have h₁ : Continuous (fun s : ℝ => a * s ^ 3) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => b * s ^ 5) := by fun_prop
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

theorem lines_eq (t Z : ℝ) : lines t Z = 2 * π * t ^ 3 / (3 * Z) := by
  rw [lines, integral_pow]
  norm_num
  ring

theorem flags_eq (t Z : ℝ) : flags t Z = 17 * t ^ 6 / (12 * Z) := by
  have h (s : ℝ) :
      s ^ 2 * (∫ u in (-(s / 2))..(s / 2), t ^ 2 - u ^ 2) =
        t ^ 2 * s ^ 3 - (1 / 12) * s ^ 5 := by
    have hi : Continuous (fun u : ℝ => u ^ 2) := by fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_pow]
    norm_num
    ring
  unfold flags
  simp_rw [h]
  rw [outer]
  ring

theorem planes_eq (t Z : ℝ) : planes t Z = t ^ 6 / (2 * Z) := by
  have h (s : ℝ) :
      s ^ 2 * (∫ u in (-(s / 2))..(s / 2), (t ^ 2 - u ^ 2) - (s ^ 2 - u ^ 2)) =
        t ^ 2 * s ^ 3 - 1 * s ^ 5 := by
    simp_rw [sub_sub_sub_cancel_right]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  unfold planes
  simp_rw [h]
  rw [outer]
  ring

/-- Subtract flags to retain the contribution of rank exactly one. -/
theorem rank_one (t Z : ℝ) :
    lines t Z - flags t Z = (2 * π * t ^ 3 / 3 - 17 * t ^ 6 / 12) / Z := by
  rw [lines_eq, flags_eq]
  ring

/-- Adding rank two leaves the correction 11/12 in the cumulative law. -/
theorem cumulative (t Z : ℝ) :
    lines t Z - flags t Z + planes t Z =
      (2 * π * t ^ 3 / 3 - 11 * t ^ 6 / 12) / Z := by
  rw [rank_one, planes_eq]
  ring

private theorem closed_slice {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ → ℝ) :
    (∫ s in Set.Icc 0 t, s ^ 2 * ∫ u in Set.Icc (-(s / 2)) (s / 2), f s u) =
    (∫ s in (0 : ℝ)..t, s ^ 2 * ∫ u in (-(s / 2))..(s / 2), f s u) := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro s hs
  have h : -(s / 2) ≤ s / 2 :=
    neg_le_self (div_nonneg hs.1 (by norm_num))
  dsimp only
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

/-- Closed intervals are valid at every nonnegative radius. -/
theorem cumulative_closed {t : ℝ} (ht : 0 ≤ t) (Z : ℝ) :
    2 * π / Z * (∫ s in Set.Icc 0 t, s ^ 2) -
    6 / Z * (∫ s in Set.Icc 0 t, s ^ 2 *
      ∫ u in Set.Icc (-(s / 2)) (s / 2), t ^ 2 - u ^ 2) +
    6 / Z * (∫ s in Set.Icc 0 t, s ^ 2 *
      ∫ u in Set.Icc (-(s / 2)) (s / 2), (t ^ 2 - u ^ 2) - (s ^ 2 - u ^ 2)) =
      (2 * π * t ^ 3 / 3 - 11 * t ^ 6 / 12) / Z := by
  rw [closed_slice ht (fun _ u => t ^ 2 - u ^ 2),
    closed_slice ht (fun s u => (t ^ 2 - u ^ 2) - (s ^ 2 - u ^ 2)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  exact cumulative t Z

end

end GrossCrossings.Directional.ThreeShortLines
