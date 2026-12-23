import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three-dimensional primitive frames: the real integrals

After the frame count has been converted to density `12 * x^3 * y / Z`,
the two regions of integration below give the joint and conditional
distribution functions. The counting formula itself is a separate input.

The first identities are for oriented integrals. The closed-box statements
record the order of the endpoints needed for the distribution functions.
-/

namespace GrossCrossings.Directional.ThreeFrameIntegral

open MeasureTheory

noncomputable section

/-- Integrate over the triangle clipped at the first coordinate `a`. -/
def joint (a b Z : ℝ) : ℝ :=
  12 / Z * ∫ x in (0 : ℝ)..a, x^3 * ∫ y in x..b, y

/-- Integrate over the second coordinate, the ratio of the two coordinates
and the remaining uniform coordinate. -/
def box (T S W Z : ℝ) : ℝ :=
  12 / Z * ∫ y in (0 : ℝ)..T, y * ∫ x in (0 : ℝ)..S*y, x^3 * ∫ _ in (0 : ℝ)..W, (1 : ℝ)

theorem joint_eq (a b Z : ℝ) :
    joint a b Z = (3*a^4*b^2/2 - a^6) / Z := by
  have h (x : ℝ) : x^3 * (∫ y in x..b, y) = b^2/2 * x^3 - 1/2 * x^5 := by
    rw [integral_id]
    ring
  have h₁ : Continuous (fun x : ℝ => b^2/2 * x^3) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => 1/2 * x^5) := by fun_prop
  unfold joint
  simp_rw [h]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  ring

theorem box_eq (T S W Z : ℝ) :
    box T S W Z = T^6*S^4*W / (2*Z) := by
  have h (y : ℝ) :
      y * (∫ x in (0 : ℝ)..S*y, x^3 * ∫ _ in (0 : ℝ)..W, (1 : ℝ)) =
        (S^4*W/4) * y^5 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const,
      integral_pow]
    norm_num
    ring
  unfold box
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem diagonal (T Z : ℝ) : joint T T Z = T^6 / (2*Z) := by
  rw [joint_eq]
  ring

theorem total (T Z : ℝ) : box T 1 1 Z = joint T T Z := by
  rw [box_eq, diagonal]
  ring

theorem diagonal_pos {T Z : ℝ} (hT : 0 < T) (hZ : 0 < Z) : 0 < joint T T Z := by
  rw [diagonal]
  positivity

/-- The normalized lower-box mass is the product of the three marginal
distribution functions when `T,S,W` are in the unit interval. -/
theorem conditional {R Z : ℝ} (hR : 0 < R) (hZ : 0 < Z) (T S W : ℝ) :
    box (R*T) S W Z / joint R R Z = T^6*S^4*W := by
  rw [div_eq_iff (diagonal_pos hR hZ).ne', box_eq, diagonal]
  ring

/-- A direct factorization in terms of the three one-coordinate boxes. -/
theorem factorization {R Z : ℝ} (hR : 0 < R) (hZ : 0 < Z) (T S W : ℝ) :
    box (R*T) S W Z / joint R R Z =
      (box (R*T) 1 1 Z / joint R R Z) * (box R S 1 Z / joint R R Z) *
      (box R 1 W Z / joint R R Z) := by
  have h (s w : ℝ) : box R s w Z / joint R R Z = s^4*w := by
    simpa using conditional hR hZ 1 s w
  rw [conditional hR hZ, conditional hR hZ, h, h]
  ring

/-- The boundary convention on the two lengths can be taken closed. -/
theorem joint_closed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (Z : ℝ) :
    12 / Z * (∫ x in Set.Icc 0 a, x^3 * ∫ y in Set.Icc x b, y) =
      (3*a^4*b^2/2 - a^6) / Z := by
  rw [← joint_eq, joint, intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro x hx
  dsimp only
  rw [intervalIntegral.integral_of_le (hx.2.trans hab), integral_Icc_eq_integral_Ioc]

/-- For unordered cutoffs the first length cannot exceed the second one.
Using a set integral makes the inner slice empty whenever `b < x`. -/
theorem joint_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (Z : ℝ) :
    12 / Z * (∫ x in Set.Icc 0 a, x^3 * ∫ y in Set.Icc x b, y) =
      (3*(min a b)^4*b^2/2 - (min a b)^6) / Z := by
  have hset : Set.Icc 0 (min a b) = Set.Icc 0 a ∩ Set.Iic b := by
    ext x
    simp only [Set.mem_Icc, le_min_iff, Set.mem_inter_iff, Set.mem_Iic, and_assoc]
  rw [← joint_closed (le_min ha hb) (min_le_right a b) Z, hset,
    ← setIntegral_indicator (f := fun x => x^3 * ∫ y in Set.Icc x b, y)
      (ht := measurableSet_Iic)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro x _
  by_cases hx : x ≤ b
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx)]
    simp [Set.Icc_eq_empty hx]

/-- All three inner intervals are ordered, including when one is a singleton. -/
theorem box_closed {T S W : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (hW : 0 ≤ W) (Z : ℝ) :
    12 / Z * (∫ y in Set.Icc 0 T, y * ∫ x in Set.Icc 0 (S*y), x^3 *
      ∫ _ in Set.Icc 0 W, (1 : ℝ)) = T^6*S^4*W / (2*Z) := by
  rw [← box_eq, box, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro y hy
  dsimp only
  rw [intervalIntegral.integral_of_le (mul_nonneg hS hy.1), ← integral_Icc_eq_integral_Ioc]
  simp_rw [intervalIntegral.integral_of_le hW, integral_Icc_eq_integral_Ioc]

end

end GrossCrossings.Directional.ThreeFrameIntegral
