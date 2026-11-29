import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An explicit splitting of a quaternion algebra from a point on its conic. -/

namespace GrossCrossings.SplitCriterion

variable {K : Type*} [Field K] [CharZero K] {a b x y : K}

private abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- Coordinates in the matrix basis `1,E,F,−EF`, where
`E = diag(1,−1)` and `F = !![0, a*b; 1, 0]`. -/
private def pack (a b r t w k : K) : Mat K :=
  !![r+t, a*b*(w-k); w+k, r-t]

private def unpackR (m : Mat K) := (m 0 0 + m 1 1)/2
private def unpackT (m : Mat K) := (m 0 0 - m 1 1)/2
private def unpackW (a b : K) (m : Mat K) := (m 1 0 + m 0 1/(a*b))/2
private def unpackK (a b : K) (m : Mat K) := (m 1 0 - m 0 1/(a*b))/2

private theorem unpack_pack (ha : a ≠ 0) (hb : b ≠ 0) (r t w k : K) :
    unpackR (pack a b r t w k) = r ∧ unpackT (pack a b r t w k) = t ∧
    unpackW a b (pack a b r t w k) = w ∧ unpackK a b (pack a b r t w k) = k := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [unpackR, unpackT, unpackW, unpackK, pack] <;>
    field_simp [ha,hb] <;> ring

private theorem pack_unpack (ha : a ≠ 0) (hb : b ≠ 0) (m : Mat K) :
    pack a b (unpackR m) (unpackT m) (unpackW a b m) (unpackK a b m) = m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unpackR, unpackT, unpackW, unpackK, pack] <;> field_simp [ha,hb] <;> ring

private def encode (x y : K) (q : QuaternionAlgebra K a 0 b) : Mat K :=
  pack a b q.re (a*x*q.imI + b*y*q.imJ) (y*q.imI-x*q.imJ) q.imK

private def decode (a b x y : K) (m : Mat K) : QuaternionAlgebra K a 0 b :=
  ⟨unpackR m, x*unpackT m+b*y*unpackW a b m, y*unpackT m-a*x*unpackW a b m, unpackK a b m⟩

private theorem decode_encode (ha : a ≠ 0) (hb : b ≠ 0) (h : a*x^2+b*y^2=1)
    (q : QuaternionAlgebra K a 0 b) : decode a b x y (encode x y q) = q := by
  obtain ⟨hr, ht, hw, hk⟩ := unpack_pack ha hb q.re (a*x*q.imI+b*y*q.imJ)
    (y*q.imI-x*q.imJ) q.imK
  apply QuaternionAlgebra.ext <;> simp only [decode, encode, hr, ht, hw, hk]
  · linear_combination q.imI*h
  · linear_combination q.imJ*h

private theorem encode_decode (ha : a ≠ 0) (hb : b ≠ 0) (h : a*x^2+b*y^2=1)
    (m : Mat K) : encode x y (decode a b x y m) = m := by
  unfold encode decode
  dsimp only
  refine Eq.trans ?_ (pack_unpack ha hb m)
  congr 1
  · linear_combination (unpackT m)*h
  · linear_combination (unpackW a b m)*h

omit [CharZero K] in
private theorem encode_mul (h : a*x^2+b*y^2=1) (q s : QuaternionAlgebra K a 0 b) :
    encode x y (q*s) = encode x y q * encode x y s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [encode, pack, Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  · linear_combination -(a*q.imI*s.imI+b*q.imJ*s.imJ)*h
  · linear_combination a*b*(q.imI*s.imJ-q.imJ*s.imI)*h
  · linear_combination (q.imJ*s.imI-q.imI*s.imJ)*h
  · linear_combination -(a*q.imI*s.imI+b*q.imJ*s.imJ)*h

/-- A rational point of the conic yields a concrete matrix-algebra isomorphism.
The formulas work even when one of the two conic coordinates vanishes. -/
def of_conic (ha : a ≠ 0) (hb : b ≠ 0) (h : a*x^2+b*y^2=1) :
    QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K where
  toFun := encode x y
  invFun := decode a b x y
  left_inv := decode_encode ha hb h
  right_inv := encode_decode ha hb h
  map_mul' := encode_mul h
  map_add' q s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [encode, pack] <;> ring
  commutes' t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [encode, pack, Matrix.algebraMap_eq_diagonal]

end GrossCrossings.SplitCriterion
