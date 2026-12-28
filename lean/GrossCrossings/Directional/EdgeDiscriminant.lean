import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discriminant on the plane of edge variables

We keep the three coordinates in the order (12,13,23). The trace
condition enters only when dropping the explicit correction in
`identity_with_trace`. All calculations are integral.
-/

namespace GrossCrossings.Directional.EdgeDiscriminant

open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def edge (d e g u x y : ℤ) : Mat := !![-g,y,x; y,-e,u; x,u,-d]

def P (d e g u x y : ℤ) : ℤ :=
  - dotProduct ![u,x,y] ((edge d e g u x y).adjugate.mulVec ![u,x,y])

def middle (d e u x y : ℤ) : ℤ := 2*u^2-2*x^2-2*y^2-d*e

def factor (a w : ℤ) : ℤ := 4*w^2-a^2

variable {d e g u x y z : ℤ}

theorem identity_with_trace (d e g u x y : ℤ) :
    4 * P d e g u x y =
      (middle d e u x y)^2 - factor e x * factor d y -
      4 * (d+e+g) * (d*x^2 + e*y^2 + 2*u*x*y) := by
  simp only [P,edge,middle,factor,adjugate_fin_three,mulVec,dotProduct,
    Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply]
  ring

theorem identity (ht : d+e+g = 0) (u x y : ℤ) :
    4 * P d e g u x y =
      (2*u^2-2*x^2-2*y^2-d*e)^2 - (4*x^2-e^2) * (4*y^2-d^2) := by
  rw [identity_with_trace,ht,mul_zero,zero_mul,sub_zero]
  rfl

/-- This identity is useful even when one of the factors vanishes. -/
theorem square_product (ht : d+e+g = 0) (hs : P d e g u x y = z^2) :
    (middle d e u x y - 2*z) * (middle d e u x y + 2*z) =
      factor e x * factor d y := by
  have h := identity_with_trace d e g u x y
  rw [ht,hs] at h
  linarith only [h]

/-- A nonzero quadratic norm whenever d and the first factor are nonzero. -/
theorem zero_norm (ht : d+e+g = 0) (hs : P d e g u x y = 0) :
    (middle d e u x y)^2 - factor e x * (2*y)^2 = -factor e x * d^2 := by
  have h := identity_with_trace d e g u x y
  rw [ht,hs] at h
  unfold factor at h ⊢
  linarith only [h]

theorem flat (u x y : ℤ) :
    P 0 0 0 u x y = (u+x+y)*(u+x-y)*(u-x+y)*(u-x-y) := by
  linarith only [identity (d := 0) (e := 0) (g := 0) (by decide) u x y]


def pairing (M : Mat) (a b c r s t : ℤ) : ℤ :=
  dotProduct ![a,b,c] (M.mulVec ![r,s,t])

def gram (M : Mat) (a b c r s t : ℤ) : ℤ :=
  pairing M a b c a b c * pairing M r s t r s t - pairing M a b c r s t ^ 2

/-- The quadratic edge part of tr(adj(Y) Z). -/
theorem edge_part (d e g u x y a b c : ℤ) :
    Matrix.trace ((!![0,a,b; a,0,c; b,c,0] : Mat).adjugate *
      !![d,u,x; u,e,y; x,y,g]) =
    pairing (edge d e g u x y) a b c a b c := by
  simp only [edge,pairing,adjugate_fin_three,mulVec,dotProduct,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply]
  ring

/-- The cross product of any two integer vectors determines the
Gram determinant of the binary restriction via the adjugate. -/
theorem cross_gram (d e g u x y a b c r s t : ℤ) :
    let M := edge d e g u x y
    gram M a b c r s t = pairing M.adjugate
      (b*t-c*s) (c*r-a*t) (a*s-b*r) (b*t-c*s) (c*r-a*t) (a*s-b*r) := by
  simp only [gram,pairing,edge,adjugate_fin_three,mulVec,dotProduct,
    Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply]
  ring

/-- Clearing denominators lets the plane be tested on integral vectors
whose cross product is an integral multiple of its normal. -/
theorem plane_gram (d e g u x y a b c r s t k : ℤ)
    (hu : b*t-c*s = k*u) (hx : c*r-a*t = k*x) (hy : a*s-b*r = k*y) :
    gram (edge d e g u x y) a b c r s t = -(k^2)*P d e g u x y := by
  rw [cross_gram,hu,hx,hy]
  simp only [pairing,P,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val]
  ring

/-- The basis (-x,u,0), (-y,0,u) is independent when u ≠ 0. -/
theorem first_chart (d e g u x y : ℤ) :
    gram (edge d e g u x y) (-x) u 0 (-y) 0 u = -(u^2)*P d e g u x y :=
  plane_gram _ _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring)

end GrossCrossings.Directional.EdgeDiscriminant
