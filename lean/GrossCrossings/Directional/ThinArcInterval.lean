import GrossCrossings.Directional.ThinArcFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-! Interval transform on the short representative of a nonzero residue. -/

open Finset AddChar ZMod
open scoped ComplexConjugate Real

noncomputable section

namespace GrossCrossings.Directional.ThinArc

variable {d : ℕ} [NeZero d]

theorem interval_le (Q : ℕ) (t : ZMod d) : ‖interval Q t‖ ≤ Q := by
  unfold interval
  refine (norm_sum_le _ _).trans ?_
  simp [Nat.card_Icc]

private theorem telescoping (Q : ℕ) (t : ZMod d) :
    (stdAddChar t - 1) * interval Q t = stdAddChar (t*((Q : ZMod d)+1)) - stdAddChar t := by
  induction Q with
  | zero => simp [interval]
  | succ Q ih =>
    have h : interval (Q+1) t = interval Q t + stdAddChar (t*((Q : ZMod d)+1)) := by
      unfold interval
      rw [sum_Icc_succ_top (by omega : 1 ≤ Q + 1)]
      simp
    rw [h, mul_add, ih, Nat.cast_succ, mul_add t ((Q : ZMod d)+1) 1, mul_one,
      AddChar.map_add_eq_mul]
    ring

private theorem chord (x : ℝ) :
    2 * Real.sin x ≤ ‖Complex.exp (((2*x:ℝ) : ℂ) * Complex.I) - 1‖ := by
  have h := Complex.im_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((-x : ℂ) * Complex.I))
  have im (y : ℝ) : (Complex.exp ((y : ℂ) * Complex.I)).im = Real.sin y := by
    rw [Complex.exp_im]
    simp
  rw [Complex.sub_im, im, ← Complex.ofReal_neg, im, Real.sin_neg,
    sub_neg_eq_add, ← two_mul] at h
  have he : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (((-x:ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-x:ℝ) : ℂ) * Complex.I) * (Complex.exp (((2*x:ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [he, norm_mul, Complex.norm_exp, show ((((-x : ℝ) : ℂ) * Complex.I)).re = 0 by simp,
    Real.exp_zero, one_mul] at h
  exact h

private theorem chord_nat (k : ℕ) (hk : 2*k ≤ d) :
    4 * (k : ℝ) / d ≤ ‖stdAddChar (k : ZMod d) - 1‖ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  let x := π * k / d
  have hx : x ≤ π / 2 := by
    rw [show x = π * k / d from rfl, div_le_div_iff₀ hd (by norm_num : (0:ℝ)<2)]
    have hk' : 2*(k : ℝ) ≤ d := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
  have he : 2 * (π : ℂ) * Complex.I * (↑(k:ℤ) : ℂ) / d =
      (((2*x:ℝ) : ℂ) * Complex.I) := by
    unfold x
    push_cast
    ring
  rw [← Int.cast_natCast (R := ZMod d) k, ZMod.stdAddChar_coe, he]
  refine le_trans ?_ (chord x)
  have hh := Real.mul_le_sin (by unfold x; positivity) hx
  have hx' : 4 * (k:ℝ) / d = 2 * (2/π*x) := by
    unfold x
    field_simp
    ring
  rw [hx']
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

/-- Length of a shortest representative, with a single residue at d/2. -/
def distance (t : ZMod d) : ℕ := min t.val (-t).val

omit [NeZero d] in
theorem distance_pos {t : ZMod d} (ht : t ≠ 0) : 0 < distance t := by
  simp [distance, Nat.pos_iff_ne_zero, ht]

theorem twice_distance (t : ZMod d) : 2*distance t ≤ d := by
  by_cases ht : t = 0
  · simp [ht,distance]
  have h : (-t).val = d - t.val := by rw [ZMod.neg_val, if_neg ht]
  unfold distance
  have := t.val_lt
  omega

theorem cast_distance (t : ZMod d) : (distance t : ZMod d) = t ∨
    (distance t : ZMod d) = -t := by
  unfold distance
  rcases le_total t.val (-t).val with h|h
  · exact Or.inl (by rw [min_eq_left h, ZMod.natCast_zmod_val])
  · exact Or.inr (by rw [min_eq_right h, ZMod.natCast_zmod_val])

theorem interval_decay (Q : ℕ) (t : ZMod d) :
    2 * distance t * ‖interval Q t‖ ≤ (d : ℝ) := by
  have hc : 4 * distance t / (d : ℝ) ≤ ‖stdAddChar t - 1‖ := by
    have hc' := chord_nat _ (twice_distance t)
    rcases cast_distance t with h|h
    · rwa [h] at hc'
    · rwa [h, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
        ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj] at hc'
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have hh : 4 * distance t / (d : ℝ) * ‖interval Q t‖ ≤ 2 := calc
    _ ≤ ‖stdAddChar t - 1‖ * ‖interval Q t‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ _ := by
      rw [← norm_mul, telescoping]
      refine (norm_sub_le _ _).trans ?_
      norm_num
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hh
  linarith

end GrossCrossings.Directional.ThinArc
