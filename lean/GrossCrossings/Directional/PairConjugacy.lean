import GrossCrossings.GrossModel

/-!
# Simultaneous conjugacy of two noncommuting pure quaternions

A first intertwiner aligns one vector. Its error on the second vector
reverses the sign on both vectors. Multiplication by their nonzero
commutator then restores both signs.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel

variable {x y X Y q : H}

private theorem pure_sum (hx : x.re = 0) (hy : y.re = 0) :
    x * y + y * x = (↑(2 * (x * y).re) : H) := by
  have h := Quaternion.self_add_star' (x * y)
  rwa [star_mul, Quaternion.star_eq_neg.mpr hx, Quaternion.star_eq_neg.mpr hy,
    neg_mul_neg] at h

/-- An error on the second vector reverses the first intertwining
relation as soon as the two scalar products agree. -/
theorem inter_diff (hx : x.re = 0) (hy : y.re = 0) (hX : X.re = 0) (hY : Y.re = 0)
    (hxy : (x * star y).re = (X * star Y).re) (hq : q * x = X * q) :
    (Y * q - q * y) * x = -(X * (Y * q - q * y)) := by
  erw [Quaternion.star_eq_neg.mpr hy, Quaternion.star_eq_neg.mpr hY, mul_neg, mul_neg,
    Quaternion.re_neg, Quaternion.re_neg, neg_inj] at hxy
  have h : (X * Y + Y * X) * q = q * (x * y + y * x) := by
    erw [pure_sum hX hY, pure_sum hx hy, hxy, Quaternion.coe_commutes]
    rfl
  rw [add_mul, mul_add, mul_assoc X Y q, mul_assoc Y X q,
    ← mul_assoc q x y, ← mul_assoc q y x, hq, mul_assoc X q y] at h
  rw [sub_mul, mul_sub, mul_assoc Y q x, hq, neg_sub, sub_eq_sub_iff_add_eq_add,
    add_comm (Y * (X * q))]
  exact h

/-- Equal squared lengths force the same reversal on the second vector. -/
theorem self_diff (hy : y.re = 0) (hY : Y.re = 0)
    (hny : Quaternion.normSq y = Quaternion.normSq Y) :
    (Y * q - q * y) * y = -(Y * (Y * q - q * y)) := by
  erw [sub_mul, mul_sub, mul_assoc Y q y, mul_assoc q y y, ← mul_assoc Y Y q,
    neg_sub, ← sq, ← sq, Quaternion.sq_eq_neg_normSq.mpr hy,
    Quaternion.sq_eq_neg_normSq.mpr hY, hny, mul_neg, neg_mul, Quaternion.coe_commutes]
  rfl

private theorem double_reversal {r s : H} (hr : r * x = -(X * r))
    (hs : s * x = -(x * s)) : (r * s) * x = X * (r * s) := by
  erw [mul_assoc, hs, mul_neg, ← mul_assoc r x s, hr, neg_mul, neg_neg, mul_assoc]
  rfl

/-- The two Gram entries on the diagonal and the single off-diagonal
entry suffice. Noncommutation also handles the antipodal first pair. -/
theorem pair_conjugacy (hx : x.re = 0) (hy : y.re = 0) (hX : X.re = 0) (hY : Y.re = 0)
    (hnx : Quaternion.normSq x = Quaternion.normSq X)
    (hny : Quaternion.normSq y = Quaternion.normSq Y)
    (hxy : (x * star y).re = (X * star Y).re) (_hx0 : x ≠ 0) (hne : x * y ≠ y * x) :
    ∃ q : H, q ≠ 0 ∧ q * x = X * q ∧ q * y = Y * q := by
  let s := y * x - x * y
  have hs : s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsx : s * x = -(x * s) := inter_diff (q := x) hx hy hx hy rfl rfl
  have hsy : s * y = -(y * s) := self_diff (q := x) hy hy rfl
  obtain ⟨q, hq0, hq⟩ : ∃ q : H, q ≠ 0 ∧ q * x = X * q := by
    by_cases h : x + X = 0
    · have he : X = -x := eq_neg_iff_add_eq_zero.mpr ((add_comm X x).trans h)
      exact ⟨s, hs, by erw [he, neg_mul, hsx]; rfl⟩
    · refine ⟨x + X, h, ?_⟩
      rw [add_mul, mul_add, ← sq, ← sq, Quaternion.sq_eq_neg_normSq.mpr hx,
        Quaternion.sq_eq_neg_normSq.mpr hX, hnx, add_comm]
  by_cases he : Y * q - q * y = 0
  · exact ⟨q, hq0, hq, (sub_eq_zero.mp he).symm⟩
  exact ⟨(Y * q - q * y) * s, mul_ne_zero he hs,
    double_reversal (inter_diff hx hy hX hY hxy hq) hsx,
    double_reversal (self_diff hy hY hny) hsy⟩

end GrossCrossings.Directional.GrossBridge
