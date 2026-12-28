import GrossCrossings.Directional.FullDFTDifference
import GrossCrossings.Directional.FullDFTLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The size of the discrete Fourier multiplier

The centered lift lies within half a turn, so Jordan's sine inequality
gives a linear lower bound with constant 4, including the zero frequency.
-/

namespace GrossCrossings.Directional.FullDFT

open ZMod
open scoped Real

private theorem half_chord (x : ℝ) :
    2 * |Real.sin x| ≤ ‖Complex.exp (2 * (x : ℂ) * Complex.I) - 1‖ := by
  have he : (Complex.exp (2 * (x : ℂ) * Complex.I) - 1) *
      Complex.exp ((-x : ℝ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((-x : ℝ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have hc := Complex.abs_im_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((-x : ℝ) * Complex.I))
  rw [← he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, he] at hc
  simpa [Complex.exp_im, sub_neg_eq_add, ← two_mul, abs_mul] using hc

variable {D : ℕ} [NeZero D]

theorem chord (r : ZMod D) :
    4 * |(center r : ℝ)| / D ≤ ‖stdAddChar r - 1‖ := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hp := Real.pi_pos
  have hk : 2 * |(center r : ℝ)| ≤ D := by exact_mod_cast center_abs r
  let x : ℝ := π * (center r : ℝ) / D
  have hx : |x| = π * |(center r : ℝ)| / D := by
    rw [show x = _ from rfl, abs_div, abs_mul, abs_of_pos hp, abs_of_pos hd]
  have hp' : |x| ≤ π / 2 := by
    rw [hx, div_le_div_iff₀ hd (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hk hp.le]
  have he : stdAddChar r = Complex.exp (2 * (x : ℂ) * Complex.I) := by
    conv_lhs => rw [← center_cast r, stdAddChar_coe]
    unfold x
    push_cast
    ring_nf
  rw [he]
  apply le_trans _ (half_chord x)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hp') (by norm_num))
  rw [hx]
  apply le_of_eq
  field_simp
  ring

/-- A quantitative summation-by-parts estimate uniform in the modulus. -/
theorem packet_chord_bound {V : Type*} [AddCommGroup V]
    (S : Finset V) (s : V → ZMod D) (w : V → ℂ)
    (a : V) (hs : ∀ v, s (v+a) = s v + s a) (r : ZMod D) (N : ℕ)
    (hw : ∀ k ≤ N, ∀ v ∉ S, ((fwdDiff a)^[k] w) v = 0) :
    (4 * |(center (r*s a) : ℝ)| / D)^N * ‖packet S s w r‖ ≤
      (D : ℝ)⁻¹ * ∑ v ∈ S, ‖((fwdDiff a)^[N] w) v‖ :=
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (chord (r*s a)) N) (norm_nonneg _)).trans
      (packet_difference_bound S s w a hs r N hw)

end GrossCrossings.Directional.FullDFT
