import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith

/-!
# A short arc for the standard additive character

We retain signed integer representatives until the final passage to
the additive character. The image of the frequency interval has no
collisions when its length is at most the modulus.
-/

namespace GrossCrossings.Directional.SignedGap

open Finset
open scoped Real

theorem arc_card {d M : ℕ} (hM : M ≤ d) :
    ((range M).image (fun u : ℕ => (u : ZMod d))).card = M := by
  rw [card_image_of_injOn, card_range]
  intro u hu v hv he
  have h := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hu).trans_le hM),
    ZMod.val_natCast_of_lt ((mem_range.mp hv).trans_le hM)] using h

private theorem char_real {d : ℕ} [NeZero d] (k : ℤ) (hk : 8 * |k| ≤ (d:ℤ)) :
    1/2 ≤ (ZMod.stdAddChar (k : ZMod d)).re := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h : 8 * |(k:ℝ)| ≤ (d:ℝ) := by exact_mod_cast hk
  have hp := Real.pi_pos
  have hθ : |2 * π * (k:ℝ) / (d:ℝ)| ≤ π / 3 := by
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by positivity : 0 < 2 * π),
      div_le_div_iff₀ hd (by norm_num : (0:ℝ) < 3)]
    linarith [mul_le_mul_of_nonneg_left h hp.le, mul_pos hp hd]
  have he : 2 * (π : ℂ) * Complex.I * k / d =
      ((2 * π * (k:ℝ) / (d:ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ZMod.stdAddChar_coe, he, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, sub_zero, Real.exp_zero, one_mul,
    Complex.mul_im, mul_one, add_zero]
  rw [← Real.cos_abs (2 * π * (k:ℝ) / (d:ℝ)), ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hθ

theorem arc_lower {d M : ℕ} [NeZero d] (hM : M ≤ d) (r : ℤ)
    (h : 8 * |r| * (M:ℤ) ≤ (d:ℤ)) :
    (M:ℝ)/2 ≤ ‖∑ j ∈ (range M).image (fun u : ℕ => (u : ZMod d)),
        ZMod.stdAddChar (-(j * (r : ZMod d)))‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  let s := (range M).image (fun u : ℕ => (u : ZMod d))
  have hs : (M:ℝ)/2 = ∑ _j ∈ s, (1:ℝ)/2 := by
    rw [sum_const, nsmul_eq_mul, show s.card = M from arc_card hM]
    ring
  rw [hs]
  apply sum_le_sum
  intro j hj
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
  have hu' : (u:ℤ) ≤ M := by exact_mod_cast (mem_range.mp hu).le
  have hk : 8 * |(-((u:ℤ)*r))| ≤ d := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u:ℤ))]
    linarith [mul_le_mul_of_nonneg_left hu' (abs_nonneg r)]
  simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast] using char_real (d:=d) _ hk

end GrossCrossings.Directional.SignedGap
