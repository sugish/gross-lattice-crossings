import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four explicit Gross norms in the two linear crossing families. -/

namespace GrossCrossings

inductive Family where
  | a14 | b14 | a11 | b11
  deriving DecidableEq, Repr

/-- The doubled Gram matrix of the ternary Clifford input
`X² + 4Y² + cZ² + uYZ + vZX + XY`. -/
def sourceGram (c u v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 1, v; 1, 8, u; v, u, 2*c]

def grossGram (c u v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![16*c-u^2, u*v-2*c, u-8*v;
     u*v-2*c, 4*c-v^2, v-2*u;
     u-8*v, v-2*u, 15]

theorem grossGram_eq_adjugate (c u v : ℤ) :
    grossGram c u v = (sourceGram c u v).adjugate := by
  rw [sourceGram, Matrix.adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [grossGram] <;> ring

def adjugateNorm (c u v x y z : ℤ) : ℤ :=
  (16*c-u^2)*x^2 + (4*c-v^2)*y^2 + 15*z^2 +
    2*((u*v-2*c)*x*y + (u-8*v)*z*x + (v-2*u)*y*z)

/-- The coordinate polynomial evaluates the Gram form on the stated vector. -/
theorem adjugateNorm_eq_dotProduct (c u v x y z : ℤ) :
    adjugateNorm c u v x y z =
      dotProduct ![x, y, z] ((sourceGram c u v).adjugate.mulVec ![x, y, z]) := by
  rw [← grossGram_eq_adjugate]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, grossGram, adjugateNorm]
  ring

namespace Family

def c : Family → ℤ → ℤ
  | .b14, k => k+1
  | _, k => k

def u : Family → ℤ
  | .a14 => 1
  | .b14 => 4
  | .a11 => 0
  | .b11 => 2

def v : Family → ℤ
  | .a11 => 1
  | _ => 0

def p : Family → ℤ → ℤ
  | .a14, k | .b14, k => 15*k-1
  | .a11, k | .b11, k => 15*k-4

def s : Family → ℤ
  | .a14 => -2
  | .b14 => -8
  | .a11 => 1
  | .b11 => -4

def norm (f : Family) (k x y z : ℤ) : ℤ :=
  adjugateNorm (f.c k) f.u f.v x y z

theorem sourceGram_det (f : Family) (k : ℤ) :
    (sourceGram (f.c k) f.u f.v).det = 2*f.p k := by
  cases f <;> simp [Matrix.det_fin_three, sourceGram, p, c, u, v] <;> ring

/-- Square completion for the entire ternary lattice. -/
theorem square_completion (f : Family) (k x y z : ℤ) :
    15*(f.norm k x y z - f.p k*x^2) =
      (15*z + f.s*y + (f.u-8*f.v)*x)^2 + f.p k*(2*y-x)^2 := by
  cases f <;> simp [norm, adjugateNorm, p, c, u, v, s] <;> ring

theorem x_bound {f : Family} {k : ℤ} (hp : 0 ≤ f.p k) (x y z : ℤ) :
    f.p k*x^2 ≤ f.norm k x y z := by
  have h := square_completion f k x y z
  linarith only [h, sq_nonneg (15*z + f.s*y + (f.u-8*f.v)*x),
    mul_nonneg hp (sq_nonneg (2*y-x))]

theorem low_x_eq_zero {f : Family} {k x y z : ℤ}
    (hp : 0 < f.p k) (h : f.norm k x y z < f.p k) : x = 0 := by
  by_contra hx
  have hx' : 1 ≤ x^2 := sq_pos_of_ne_zero hx
  have hpx := mul_le_mul_of_nonneg_left hx' hp.le
  rw [mul_one] at hpx
  exact (not_lt_of_ge (hpx.trans (x_bound hp.le x y z))) h

theorem binary_identity (f : Family) (k y z : ℤ) :
    15*f.norm k 0 y z = (15*z + f.s*y)^2 + 4*f.p k*y^2 := by
  have h := square_completion f k 0 y z
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero] at h
  rw [h]
  ring

theorem low_y_cases {f : Family} {k x y z : ℤ}
    (hp : 0 < f.p k) (h : f.norm k x y z < f.p k) :
    y = -1 ∨ y = 0 ∨ y = 1 := by
  obtain rfl := low_x_eq_zero hp h
  have hy : y^2 < 4 := by
    by_contra! hsq
    have hm := mul_le_mul_of_nonneg_left hsq hp.le
    nlinarith only [binary_identity f k y z, sq_nonneg (15*z + f.s*y), hm, h, hp]
  by_contra! hbad
  have hsplit : y ≤ -2 ∨ 2 ≤ y := by omega
  rcases hsplit with hl | hr
  · nlinarith only [hy, mul_nonneg (show 0 ≤ -y-2 by omega) (show 0 ≤ -y+2 by omega)]
  · nlinarith only [hy, mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ y+2 by omega)]

theorem axis (f : Family) (k z : ℤ) : f.norm k 0 0 z = 15*z^2 := by
  simp [norm, adjugateNorm]

end Family
end GrossCrossings
