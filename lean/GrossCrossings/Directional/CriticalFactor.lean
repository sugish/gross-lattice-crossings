import GrossCrossings.Directional.JointLocal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Local inclusion-exclusion and the critical-width moment factors

The real variable x stands for the reciprocal of a prime. The finite
field calculation counts the actual symmetric blocks, with weight zero
at the origin. All power bounds hold for each nonnegative integer k.
-/

namespace GrossCrossings.Directional.CriticalFactor

open Finset

noncomputable section

/-- Overlap between a singular determinant and a nonprimitive triple
is removed at the same prime before expanding the Euler product. -/
theorem local_ie (a b u p : ℤ) (t : ℝ) :
    (if p ∣ a ∧ p ∣ b ∧ p ∣ u then 0 else if p ∣ a*b-u^2 then t else 1) =
      1 + (if p ∣ a*b-u^2 then t-1 else 0) -
        (if p ∣ a ∧ p ∣ b ∧ p ∣ u then t else 0) := by
  by_cases h : p ∣ a ∧ p ∣ b ∧ p ∣ u
  · have hd : p ∣ a*b-u^2 := dvd_sub (dvd_mul_of_dvd_left h.1 _)
      (by rw [sq]; exact dvd_mul_of_dvd_left h.2.2 _)
    rw [if_pos h, if_pos hd, if_pos h]
    ring
  · rw [if_neg h, if_neg h]
    split <;> ring

def base (x : ℝ) := 1 - x^2 - x^3 + x^4

def ratio (x : ℝ) := 1 / (1 + x - x^3)

def weight (x : ℝ) (k : ℕ) := (1-x) * ratio x ^ k

def average (x t : ℝ) := 1 - x + (x - x^3)*t

theorem base_eq (x : ℝ) : base x = (1-x)*(1+x-x^3) := by
  unfold base
  ring

theorem average_zero (x : ℝ) : average x 0 = 1-x := by simp [average]

theorem average_base (x : ℝ) : average x (weight x 0) = base x := by
  simp only [average, weight, pow_zero, mul_one, base]
  ring

private theorem cube_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x^3 ≤ x := by
  calc
    _ = x*x*x := by ring
    _ ≤ x*x := mul_le_of_le_one_right (by positivity) hx'
    _ ≤ x := mul_le_of_le_one_right hx hx'

theorem ratio_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < ratio x ∧ ratio x ≤ 1 ∧ 1-x ≤ ratio x := by
  have h₃ := cube_le hx hx'
  have hd : 0 < 1+x-x^3 := by linarith
  unfold ratio
  refine ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith), (le_div_iff₀ hd).mpr ?_⟩
  nlinarith only [sq_nonneg x, mul_nonneg (sub_nonneg.mpr hx') (pow_nonneg hx 3)]

theorem ratio_eq {x : ℝ} (hx : x < 1) : ratio x = (1-x)/base x := by
  rw [ratio, base_eq]
  exact (mul_div_mul_left (1:ℝ) (1+x-x^3) (sub_ne_zero.mpr hx.ne')).symm.trans
    (by rw [mul_one])

/-- The factor (k+1)/p replaces 1/p in the absolute divisor sum. -/
theorem weight_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    0 ≤ weight x k ∧ weight x k ≤ 1 ∧ 1 - weight x k ≤ ((k : ℝ)+1)*x := by
  obtain ⟨hp, hu, hl⟩ := ratio_bounds hx hx'
  induction k with
  | zero =>
    simp only [weight, pow_zero, mul_one, Nat.cast_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  | succ k ih =>
    rw [show weight x (k+1) = weight x k * ratio x by rw [weight, weight, pow_succ, mul_assoc]]
    refine ⟨mul_nonneg ih.1 hp.le, mul_le_one₀ ih.2.1 hp.le hu, ?_⟩
    rw [Nat.cast_succ]
    nlinarith only [ih.2.2, mul_le_mul_of_nonneg_left hl ih.1,
      mul_le_mul_of_nonneg_right ih.2.1 hx]

/-- A summable bound on the loss in each local mean. -/
theorem average_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    0 ≤ 1 - average x (weight x k) ∧
    1 - average x (weight x k) ≤ ((k : ℝ)+2)*x^2 := by
  obtain ⟨hw, hw', hb⟩ := weight_bounds hx hx' k
  have hc : x^3 ≤ x^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hx'
  unfold average
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hw') hx, mul_nonneg (pow_nonneg hx 3) hw]
  · nlinarith only [mul_le_mul_of_nonneg_right hb hx,
      mul_le_of_le_one_right (pow_nonneg hx 3) hw', hc]

/-- Normalizing by the zeroth moment gives the k-th moment of a
two-point distribution with masses f and 1-f at 1 and f. -/
theorem moment_factor {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    average x (weight x k) = base x * (ratio x + (1-ratio x)*ratio x^k) := by
  have hd : 1+x-x^3 ≠ 0 := by linarith [cube_le hx hx']
  have hf : (1+x-x^3) * ratio x = 1 := by
    rw [ratio, mul_one_div, div_self hd]
  rw [average, weight, base_eq]
  linear_combination (1-x)*(ratio x^k-1)*hf

variable {p : ℕ} [Fact p.Prime]

/-- Weighted block count over the whole residue field. -/
def point (t : ℝ) (z : ZMod p × ZMod p × ZMod p) : ℝ :=
  if z = 0 then 0 else if z.1 * z.2.1 = z.2.2^2 then t else 1

theorem local_sum (t : ℝ) :
    (∑ z : ZMod p × ZMod p × ZMod p, point t z) =
      (p : ℝ)^3 - 1 + ((p : ℝ)^2-1)*(t-1) := by
  have hp : p.Prime := Fact.out
  have h1 : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  calc
    _ = ∑ z : ZMod p × ZMod p × ZMod p,
        ((1 : ℝ) - (if z = 0 then 1 else 0) +
          (if z ≠ 0 ∧ z.1 * z.2.1 = z.2.2^2 then t-1 else 0)) := by
      refine sum_congr rfl fun z _ => ?_
      unfold point
      by_cases hz : z = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        split <;> ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, JointLocal.nonzero_singular_prime, card_univ, Fintype.card_prod, ZMod.card,
        Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_mul]
      ring

theorem local_average (t : ℝ) :
    (∑ z : ZMod p × ZMod p × ZMod p, point t z) / (p : ℝ)^3 =
      average (1/(p : ℝ)) t := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [local_sum, average]
  field_simp
  ring

end

end GrossCrossings.Directional.CriticalFactor
