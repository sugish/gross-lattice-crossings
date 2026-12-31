import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith

/-! # Complex cube roots and their cyclic labels

Multiplication by the counterclockwise generator adds one to the label.
The conjugation formulas use the complex values of the roots.
-/

namespace GrossCrossings.Directional.LensCubeRoot30

noncomputable section

abbrev C := rootsOfUnity 3 ℂ

/-- The generator with argument `2 * π / 3`. -/
def w : C := (Complex.isPrimitiveRoot_exp 3 (by decide)).toRootsOfUnity

theorem w_primitive : IsPrimitiveRoot (w.val : ℂ) 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

theorem w_ne_one : w ≠ 1 := by
  intro h
  exact w_primitive.ne_one (by decide) (congrArg (fun c : C => (c.val : ℂ)) h)

theorem pow_three (c : C) : (c.val : ℂ) ^ 3 = 1 :=
  (mem_rootsOfUnity' 3 c.val).mp c.property

theorem w_pow_three : (w.val : ℂ) ^ 3 = 1 := pow_three w

theorem star_mul_self (c : C) : star (c.val : ℂ) * (c.val : ℂ) = 1 := by
  change (starRingEnd ℂ) (c.val : ℂ) * (c.val : ℂ) = 1
  rw [Complex.conj_rootsOfUnity c.property]
  exact c.val.inv_mul

theorem star_eq_sq (c : C) : star (c.val : ℂ) = (c.val : ℂ) ^ 2 := by
  apply mul_right_cancel₀ c.val.ne_zero
  rw [star_mul_self, ← pow_succ, pow_three]

theorem w_re : (w.val : ℂ).re = -1 / 2 := by
  have h := w_primitive.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    ← star_eq_sq] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
    Complex.zero_re] at hr
  linarith

private theorem w_unit_primitive : IsPrimitiveRoot w.val 3 :=
  IsPrimitiveRoot.coe_units_iff.mp w_primitive

/-- The exponent relative to `w`, viewed modulo three. -/
def label (c : C) : ZMod 3 :=
  w_unit_primitive.zmodEquivZPowers.symm
    (Additive.ofMul ⟨c.val, w_unit_primitive.zpowers_eq.symm ▸ c.property⟩)

theorem label_mul (a b : C) : label (a * b) = label a + label b :=
  map_add w_unit_primitive.zmodEquivZPowers.symm
    (Additive.ofMul ⟨a.val, w_unit_primitive.zpowers_eq.symm ▸ a.property⟩)
    (Additive.ofMul ⟨b.val, w_unit_primitive.zpowers_eq.symm ▸ b.property⟩)

theorem label_w : label w = 1 := by
  simpa only [label, pow_one, Nat.cast_one] using
    w_unit_primitive.zmodEquivZPowers_symm_apply_pow 1

theorem label_w_mul (c : C) : label (w * c) = label c + 1 := by
  rw [label_mul, label_w, add_comm]

theorem label_inv_w_mul (c : C) : label (w⁻¹ * c) = label c - 1 := by
  rw [eq_sub_iff_add_eq, ← label_w_mul, mul_inv_cancel_left]

end

end GrossCrossings.Directional.LensCubeRoot30
