import GrossCrossings.Directional.LensSphere31
import Mathlib.Tactic.LinearCombination

/-!
# Ties of the two projection scores

For a nonzero complex coordinate, a tie on the real axis and a tie on
the imaginary axis would give antipodal roots of unity. Odd order alone
rules this out.
-/

namespace GrossCrossings.Directional.LensTies41

open LensSphere31
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {z : ℂ} {a b c d : C p}

private theorem conj_inv (a : C p) : conj ((a⁻¹).val : ℂ) = (a.val : ℂ) := by
  apply mul_right_cancel₀ (a⁻¹).val.ne_zero
  rw [Complex.conj_mul', norm_scalar]
  simp

omit [NeZero p] in
private theorem balance (hab : a ≠ b) (w : ℂ)
    (he : ((a⁻¹).val : ℂ) * z + a.val * w = ((b⁻¹).val : ℂ) * z + b.val * w) :
    z = ((a * b).val : ℂ) * w := by
  have hne : (b.val : ℂ) ≠ (a.val : ℂ) := fun h => hab (Subtype.ext (Units.ext h.symm))
  have ha : (a.val : ℂ) * ((a⁻¹).val : ℂ) = 1 := a.val.mul_inv
  have hb : (b.val : ℂ) * ((b⁻¹).val : ℂ) = 1 := b.val.mul_inv
  change z = (a.val : ℂ) * (b.val : ℂ) * w
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination (a.val : ℂ) * (b.val : ℂ) * he -
    (b.val : ℂ) * z * ha + (a.val : ℂ) * z * hb

private theorem real_sum {x y : ℂ} (h : x.re = y.re) :
    x + conj x = y + conj y := by
  apply Complex.ext <;> simp [h]

private theorem imag_diff {x y : ℂ} (h : x.im = y.im) :
    x - conj x = y - conj y := by
  apply Complex.ext <;> simp [h]

/-- A tie between different real scores determines the phase quotient. -/
theorem re_tie (hz : z ≠ 0) (hab : a ≠ b)
    (h : (((a⁻¹).val : ℂ) * z).re = (((b⁻¹).val : ℂ) * z).re) :
    z / conj z = ((a * b).val : ℂ) := by
  have he := real_sum h
  rw [map_mul, map_mul, conj_inv, conj_inv] at he
  exact (div_eq_iff (show conj z ≠ 0 by simpa using hz)).mpr (balance hab (conj z) he)

/-- The imaginary-axis tie introduces the opposite sign. -/
theorem im_tie (hz : z ≠ 0) (hab : a ≠ b)
    (h : (((a⁻¹).val : ℂ) * z).im = (((b⁻¹).val : ℂ) * z).im) :
    z / conj z = -((a * b).val : ℂ) := by
  have he := imag_diff h
  rw [map_mul, map_mul, conj_inv, conj_inv] at he
  apply (div_eq_iff (show conj z ≠ 0 by simpa using hz)).mpr
  rw [neg_mul, ← mul_neg]
  apply balance hab
  simpa only [sub_eq_add_neg, mul_neg] using he

/-- The two pairs of distinct roots need not be the same pair. -/
theorem no_both (ho : Odd p) (hz : z ≠ 0) (hab : a ≠ b) (hcd : c ≠ d)
    (hr : (((a⁻¹).val : ℂ) * z).re = (((b⁻¹).val : ℂ) * z).re)
    (hi : (((c⁻¹).val : ℂ) * z).im = (((d⁻¹).val : ℂ) * z).im) : False := by
  have h := (re_tie hz hab hr).symm.trans (im_tie hz hcd hi)
  have hp (w : C p) : (w.val : ℂ) ^ p = 1 := (mem_rootsOfUnity' p w.val).mp w.property
  have he := congrArg (fun x : ℂ => x ^ p) h
  rw [ho.neg_pow, hp, hp] at he
  norm_num at he

/-- One full score list has no repeated value. -/
theorem injective_or (ho : Odd p) (hz : z ≠ 0) :
    Function.Injective (fun a : C p => (((a⁻¹).val : ℂ) * z).re) ∨
    Function.Injective (fun a : C p => (((a⁻¹).val : ℂ) * z).im) := by
  by_cases h : Function.Injective (fun a : C p => (((a⁻¹).val : ℂ) * z).re)
  · exact Or.inl h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨a, b, hr, hab⟩ := h
  right
  intro c d hi
  by_contra hcd
  exact no_both ho hz hab hcd hr hi

#print axioms re_tie
#print axioms im_tie
#print axioms no_both
#print axioms injective_or

end GrossCrossings.Directional.LensTies41
