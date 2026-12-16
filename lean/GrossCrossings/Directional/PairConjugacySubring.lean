import GrossCrossings.Directional.PairConjugacy
import Mathlib.Algebra.Ring.Subring.Basic

/-! The simultaneous intertwiner can be chosen inside any common subring. -/

namespace GrossCrossings.Directional.GrossBridge

open GrossModel

variable {x y X Y : H}

private theorem compose_reversals {r s : H} (hr : r * x = -(X * r))
    (hs : s * x = -(x * s)) : (r * s) * x = X * (r * s) := by
  erw [mul_assoc, hs, mul_neg, ← mul_assoc r x s, hr, neg_mul, neg_neg, mul_assoc]
  rfl

/-- All the operations producing the nonzero simultaneous intertwiner
preserve the common subring. In particular, no division is needed. -/
theorem pair_conjugacy_subring (hx : x.re = 0) (hy : y.re = 0) (hX : X.re = 0) (hY : Y.re = 0)
    (hnx : Quaternion.normSq x = Quaternion.normSq X)
    (hny : Quaternion.normSq y = Quaternion.normSq Y)
    (hxy : (x * star y).re = (X * star Y).re) (_hx0 : x ≠ 0) (hne : x * y ≠ y * x)
    (A : Subring H) (hxa : x ∈ A) (hya : y ∈ A) (hXa : X ∈ A) (hYa : Y ∈ A) :
    ∃ q : H, q ∈ A ∧ q ≠ 0 ∧ q * x = X * q ∧ q * y = Y * q := by
  let s := y * x - x * y
  have hsa : s ∈ A := A.sub_mem (A.mul_mem hya hxa) (A.mul_mem hxa hya)
  have hs : s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsx : s * x = -(x * s) := inter_diff (q := x) hx hy hx hy rfl rfl
  have hsy : s * y = -(y * s) := self_diff (q := x) hy hy rfl
  obtain ⟨q, hqa, hq0, hq⟩ : ∃ q : H, q ∈ A ∧ q ≠ 0 ∧ q * x = X * q := by
    by_cases h : x + X = 0
    · have he : X = -x := eq_neg_iff_add_eq_zero.mpr ((add_comm X x).trans h)
      exact ⟨s, hsa, hs, by erw [he, neg_mul, hsx]; rfl⟩
    · refine ⟨x + X, A.add_mem hxa hXa, h, ?_⟩
      rw [add_mul, mul_add, ← sq, ← sq, Quaternion.sq_eq_neg_normSq.mpr hx,
        Quaternion.sq_eq_neg_normSq.mpr hX, hnx, add_comm]
  by_cases he : Y * q - q * y = 0
  · exact ⟨q, hqa, hq0, hq, (sub_eq_zero.mp he).symm⟩
  have hra := A.sub_mem (A.mul_mem hYa hqa) (A.mul_mem hqa hya)
  exact ⟨(Y * q - q * y) * s, A.mul_mem hra hsa, mul_ne_zero he hs,
    compose_reversals (inter_diff hx hy hX hY hxy hq) hsx,
    compose_reversals (self_diff hy hY hny) hsy⟩

end GrossCrossings.Directional.GrossBridge
