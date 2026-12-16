import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite radial lower bound for the real Fejér power polynomial.
We retain a nonnegative square of the geometric sum in the induction.
Neither the division by 1-z nor a limiting argument on the circle is needed.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace GrossCrossings.Directional

def fejerPower (z : ℂ) (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 N, (1-(m:ℝ)/((N:ℝ)+1))*(z^m).re

namespace Fejer

def geom (z : ℂ) (n : ℕ) : ℂ := ∑ j ∈ range (n+1), z^j

private def triangle (z : ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ((n:ℝ)-j)*(z^(j+1)).re

private theorem rescale (z : ℂ) (n : ℕ) :
    ((n:ℝ)+1)*fejerPower z n = triangle z n := by
  unfold fejerPower triangle
  rw [← Ico_succ_right_eq_Icc]
  change ((n:ℝ)+1)*(∑ m ∈ Ico 1 (n+1), (1-(m:ℝ)/((n:ℝ)+1))*(z^m).re) = _
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm 1 j, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem geom_step (z : ℂ) (n : ℕ) :
    geom z (n+1) = 1+z*geom z n := by
  unfold geom
  rw [sum_range_succ', pow_zero, add_comm, mul_sum]
  simp only [pow_succ']

private theorem triangle_step (z : ℂ) (n : ℕ) :
    triangle z (n+1) = triangle z n + (z*geom z n).re := by
  have term (j : ℕ) :
      (((n+1:ℕ):ℝ)-j)*(z^(j+1)).re =
      ((n:ℝ)-j)*(z^(j+1)).re + (z^(j+1)).re := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  unfold triangle geom
  rw [sum_range_succ, sum_congr rfl (fun j _ => term j), sum_add_distrib,
    mul_sum, Complex.re_sum, sum_range_succ (fun j => (z*z^j).re)]
  simp only [Nat.cast_add, Nat.cast_one, pow_succ']
  ring

/-- The one-step defect is a sum of two nonnegative terms, even at
z = 0 or on the boundary of the disk. -/
private theorem step {z : ℂ} (hz : ‖z‖ ≤ 1) (w : ℂ) :
    ‖z‖*(1+‖z‖)*‖1+z*w‖^2 ≤
    ‖z‖*(1+‖z‖)*‖w‖^2 + 2*(1+‖z‖)*(z*w).re + 2*‖z‖ := by
  have hn : ‖1+z*w‖^2 = 1+(‖z‖*‖w‖)^2+2*(z*w).re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,norm_mul]
    simp
  have ha : 0 ≤ (z*w).re+‖z‖*‖w‖ := by
    have hb := Complex.abs_re_le_norm (z*w)
    rw [norm_mul, abs_le] at hb
    linarith only [hb.1]
  rw [hn]
  have defect := mul_nonneg (sub_nonneg.mpr hz)
    (add_nonneg (mul_nonneg (show 0 ≤ 2*(1+‖z‖) by positivity) ha)
      (mul_nonneg (norm_nonneg z) (sq_nonneg (1-(1+‖z‖)*‖w‖))))
  linarith only [defect]

/-- The triangle retains the initial defect and the final geometric sum. -/
theorem energy {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z‖*(1+‖z‖)*‖geom z n‖^2 + ‖z‖*(1-‖z‖) ≤
      2*(1+‖z‖)*(((n:ℝ)+1)*fejerPower z n)+2*‖z‖*((n:ℝ)+1) := by
  simp only [rescale]
  induction n with
  | zero =>
    simp [geom,triangle]
    linarith
  | succ n ih =>
    rw [geom_step,triangle_step,Nat.cast_add,Nat.cast_one]
    linarith only [ih,step hz (geom z n)]

end Fejer

/-- A radial bound that implies both the half-unit and linear estimates. -/
theorem fejer_radial {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    -‖z‖/(1+‖z‖) ≤ fejerPower z N := by
  apply (div_le_iff₀ (by positivity : 0 < 1+‖z‖)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)+1 by positivity)
  linarith only [Fejer.energy hz N,
    mul_nonneg (show 0 ≤ ‖z‖*(1+‖z‖) by positivity) (sq_nonneg ‖Fejer.geom z N‖),
    mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]

theorem fejer_half {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    -1/2 ≤ fejerPower z N := by
  apply le_trans _ (fejer_radial hz N)
  apply (le_div_iff₀ (by positivity : 0 < 1+‖z‖)).mpr
  linarith only [hz]

theorem fejer_linear {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    -‖z‖ ≤ fejerPower z N := by
  apply le_trans _ (fejer_radial hz N)
  apply (le_div_iff₀ (by positivity : 0 < 1+‖z‖)).mpr
  linarith only [sq_nonneg ‖z‖]

theorem fejer_twice {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    -2*‖z‖ ≤ fejerPower z N := by
  linarith only [fejer_linear hz N, norm_nonneg z]

theorem fejer_one (N : ℕ) : fejerPower 1 N = (N:ℝ)/2 := by
  apply mul_left_cancel₀ (show (N:ℝ)+1 ≠ 0 by positivity)
  rw [Fejer.rescale]
  induction N with
  | zero => simp [Fejer.triangle]
  | succ n ih =>
    rw [Fejer.triangle_step,ih]
    simp [Fejer.geom]
    ring

namespace Fejer

/-- Multiplying by 1 + Re(u^m) preserves nonnegative weights for ‖u‖ ≤ 1. -/
def tilted (u z : ℂ) (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 N, (1-(m:ℝ)/((N:ℝ)+1))*(1+(u^m).re)*(z^m).re

theorem tilted_identity (u z : ℂ) (N : ℕ) :
    2*tilted u z N = 2*fejerPower z N + fejerPower (z*u) N +
      fejerPower (z*conj u) N := by
  unfold tilted fejerPower
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_pow,← map_pow,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem tilted_lower {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 1) (N : ℕ) :
    0 ≤ tilted u z N + 2*‖z‖ := by
  have h₁ : ‖z*u‖ = ‖z‖ := by simp [hu]
  have h₂ : ‖z*conj u‖ = ‖z‖ := by simp [hu]
  have ha := fejer_linear (h₁.le.trans hz) N
  have hb := fejer_linear (h₂.le.trans hz) N
  rw [h₁] at ha
  rw [h₂] at hb
  linarith only [tilted_identity u z N,fejer_linear hz N,ha,hb]

theorem tilted_peak {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    (N:ℝ)/4 < tilted (conj z) z N + 2*‖z‖ := by
  have he := tilted_identity (conj z) z N
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one,fejer_one] at he
  have hh : ‖z*conj (conj z)‖ ≤ 1 := by simp [hz]
  linarith only [he,fejer_half hz.le N,fejer_half hh N,hz]

end Fejer

end GrossCrossings.Directional
