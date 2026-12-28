import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Completing the standard Gram matrix from two entries

In the four-dimensional lattice argument the second standard diagonal
can be recovered from the other entries and the two equal determinants,
even when the length bound for the second vector alone is too large
for rounding its squared Euclidean length.
-/

namespace GrossCrossings.Directional.Diagonal
open Matrix

abbrev Binary := Matrix (Fin 2) (Fin 2) ℤ

theorem det_of_congruence {F G X Y : Binary}
    (hn : F.det ≠ 0) (hdet : F.det = G.det)
    (hg : Xᵀ * F * X = Yᵀ * G * Y) :
    (Xᵀ * X).det = (Yᵀ * Y).det := by
  have h := congrArg Matrix.det hg
  simp only [det_mul,det_transpose,← hdet] at h
  simp only [det_mul,det_transpose]
  apply mul_left_cancel₀ hn
  calc
    _ = X.det * F.det * X.det := by ring
    _ = Y.det * F.det * Y.det := h
    _ = _ := by ring

theorem complete_gram {F G X Y : Binary}
    (hn : F.det ≠ 0) (hdet : F.det = G.det)
    (hg : Xᵀ * F * X = Yᵀ * G * Y)
    (hx : (Xᵀ * X) 0 0 ≠ 0)
    (hfirst : (Xᵀ * X) 0 0 = (Yᵀ * Y) 0 0)
    (hmixed : (Xᵀ * X) 0 1 = (Yᵀ * Y) 0 1) :
    Xᵀ * X = Yᵀ * Y := by
  have hsym (A : Binary) : (Aᵀ * A) 1 0 = (Aᵀ * A) 0 1 := by
    change (Aᵀ * A)ᵀ 0 1 = _
    rw [transpose_mul,transpose_transpose]
  have h' := det_of_congruence hn hdet hg
  rw [det_fin_two,det_fin_two,hsym X,hsym Y,← hfirst,← hmixed] at h'
  have hlast := mul_left_cancel₀ hx (sub_left_inj.mp h')
  ext i j
  fin_cases i <;> fin_cases j
  · exact hfirst
  · exact hmixed
  · exact (hsym X).trans (hmixed.trans (hsym Y).symm)
  · exact hlast

end GrossCrossings.Directional.Diagonal
