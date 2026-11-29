import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

/-! The plane determinant of a Gross lattice in even ternary Clifford coordinates. -/

namespace GrossCrossings.Plane

open Matrix

abbrev Vec := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

/-- The integral bilinear pairing in the Gross basis of a ternary Clifford order. -/
def grossForm (M : Mat) : LinearMap.BilinForm ℤ Vec := Matrix.toBilin' M.adjugate

theorem grossForm_symmetric {M : Mat} (hM : M.IsSymm) :
    (grossForm M).IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.mpr hM.adjugate

/-- The rank-three Cauchy--Binet identity, with the three minors of two vectors
arranged as their cross product. -/
theorem gram_eq_adjugate (G : Mat) (hG : G.IsSymm) (x y : Vec) :
    Matrix.toBilin' G x x * Matrix.toBilin' G y y - (Matrix.toBilin' G x y) ^ 2 =
      Matrix.toBilin' G.adjugate (crossProduct x y) (crossProduct x y) := by
  rw [Matrix.adjugate_fin_three]
  simp only [Matrix.toBilin'_apply, Fin.sum_univ_three, cross_apply, Matrix.cons_val,
    Matrix.of_apply, hG.apply 0 1, hG.apply 0 2, hG.apply 1 2]
  ring

/-- An even diagonal and symmetry suffice for evenness on all integral vectors. -/
theorem even_self (M : Mat) (hM : M.IsSymm) (hdiag : ∀ i, Even (M i i)) (z : Vec) :
    Even (Matrix.toBilin' M z z) := by
  obtain ⟨a, ha⟩ := hdiag 0
  obtain ⟨b, hb⟩ := hdiag 1
  obtain ⟨c, hc⟩ := hdiag 2
  refine ⟨a * z 0 ^ 2 + b * z 1 ^ 2 + c * z 2 ^ 2 +
    M 0 1 * z 0 * z 1 + M 0 2 * z 0 * z 2 + M 1 2 * z 1 * z 2, ?_⟩
  simp only [Matrix.toBilin'_apply, Fin.sum_univ_three, hM.apply 0 1, hM.apply 0 2,
    hM.apply 1 2, ha, hb, hc]
  ring

/-- In Clifford coordinates the plane determinant is the discriminant of the
ternary Gram matrix times its quadratic expression on the cross product. -/
theorem gross_gram_identity (M : Mat) (hM : M.IsSymm) (x y : Vec) :
    grossForm M x x * grossForm M y y - (grossForm M x y) ^ 2 =
      M.det * Matrix.toBilin' M (crossProduct x y) (crossProduct x y) := by
  unfold grossForm
  have hadj : M.adjugate.adjugate = M.det • M := by
    simpa only [Fintype.card_fin, Nat.reduceSub, pow_one] using M.adjugate_adjugate'
  rw [gram_eq_adjugate M.adjugate hM.adjugate, hadj, map_smul]
  rfl

/-- Thus the integer quotient used to label shortest-vector cosets exists
for every pair, including linearly dependent pairs. -/
theorem four_mul_dvd_gram (M : Mat) (p : ℤ) (hM : M.IsSymm)
    (hdiag : ∀ i, Even (M i i)) (hdet : M.det = 2 * p) (x y : Vec) :
    4 * p ∣ grossForm M x x * grossForm M y y - (grossForm M x y) ^ 2 := by
  obtain ⟨q, hq⟩ := even_self M hM hdiag (crossProduct x y)
  refine ⟨q, ?_⟩
  rw [gross_gram_identity M hM, hdet, hq]
  ring

/-- For a positive form, a plane of nonzero coordinate cross product has
squared area at least `4 * p`. -/
theorem four_mul_le_gram (M : Mat) (p : ℤ) (hp : 0 < p) (hM : M.IsSymm)
    (hdiag : ∀ i, Even (M i i)) (hdet : M.det = 2 * p)
    (hpos : ∀ z : Vec, z ≠ 0 → 0 < Matrix.toBilin' M z z)
    (x y : Vec) (hxy : crossProduct x y ≠ 0) :
    4 * p ≤ grossForm M x x * grossForm M y y - (grossForm M x y) ^ 2 := by
  apply Int.le_of_dvd _ (four_mul_dvd_gram M p hM hdiag hdet x y)
  rw [gross_gram_identity M hM, hdet]
  exact mul_pos (mul_pos (by decide) hp) (hpos _ hxy)

end GrossCrossings.Plane
