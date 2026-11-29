import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rank-four discriminant argument for arbitrary definite quaternion orders.
The order is presented in its real Hamilton embedding by the four columns of
a matrix.  Its integral span, rather than a list of Clifford examples, is
used throughout. -/

namespace GrossCrossings.GrossModel

open Matrix

noncomputable section

abbrev H := Quaternion ℝ
abbrev Four := Fin 4

/-- Coordinates in the Hamilton basis `1,i,j,k`. -/
def coords (a : H) : Four → ℝ := ![a.re, a.imI, a.imJ, a.imK]

def columns (q : Four → H) : Matrix Four Four ℝ := fun i j => coords (q j) i

/-- The positive reduced trace pairing is twice the Euclidean pairing on
Hamilton's quaternions. -/
def traceGram (B : Matrix Four Four ℝ) : Matrix Four Four ℝ :=
  (2 : ℝ) • (B.transpose * B)

theorem traceGram_det (B : Matrix Four Four ℝ) :
    (traceGram B).det = (4 * B.det)^2 := by
  unfold traceGram
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose]
  simp
  ring

/-- The Gram entries are actual reduced traces of products with conjugates. -/
theorem traceGram_columns (q : Four → H) (i j : Four) :
    traceGram (columns q) i j = 2 * (q i * star (q j)).re := by
  simp [traceGram, columns, coords, Matrix.mul_apply, Fin.sum_univ_succ, Quaternion.re_mul]
  ring

private theorem det_unit_column (B : Matrix Four Four ℝ) (h0 : B 0 0 = 1)
    (hrest : ∀ i : Fin 3, B i.succ 0 = 0) :
    B.det = (B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h0, hrest]

/-- Doubling the projections of the last three order generators gives a
Gram determinant of `4p²` for the Gross lattice (covolume `2p`). -/
theorem grossGram_det (p : ℕ) (B : Matrix Four Four ℝ) (h0 : B 0 0 = 1)
    (hrest : ∀ i : Fin 3, B i.succ 0 = 0)
    (hd : (traceGram B).det = (p : ℝ)^2) :
    let C := (2 : ℝ) • B.submatrix Fin.succ Fin.succ
    (C.transpose * C).det = 4 * (p : ℝ)^2 := by
  dsimp only
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    ← det_unit_column B h0 hrest, ← hd, traceGram_det]
  simp
  ring

/-- The image of the coordinate lattice of the four quaternion generators. -/
def InSpan (B : Matrix Four Four ℝ) (a : H) : Prop :=
  ∃ n : Four → ℤ, B *ᵥ (fun j => (n j : ℝ)) = coords a

theorem columns_factor (B : Matrix Four Four ℝ) (q : Four → H)
    (hq : ∀ j, InSpan B (q j)) :
    ∃ N : Matrix Four Four ℤ, columns q = B * N.map (fun z => (z : ℝ)) := by
  choose n hn using hq
  refine ⟨fun i j => n j i, ?_⟩
  ext i j
  exact (congrFun (hn j) i).symm

/-- The Gross projection `2a - trd(a)` is `a - conjugate(a)`. -/
def gross (a : H) : H := a - star a

/-- Squared area of the two vectors, computed by their Euclidean Gram determinant. -/
def areaSq (x y : H) : ℝ :=
  Quaternion.normSq x * Quaternion.normSq y - (x * star y).re ^ 2

/-- The determinant of the order frame `1,a,b,ab` is one sixteenth
of the squared area of the corresponding pair of Gross vectors. -/
theorem gross_area_frame (a b : H) :
    areaSq (gross a) (gross b) = 16 * (columns ![1, a, b, a*b]).det := by
  rw [det_unit_column (columns ![1, a, b, a*b]) (by rfl) (by intro i; fin_cases i <;> rfl)]
  simp [areaSq, gross, Quaternion.normSq_def', columns, coords,
    Matrix.det_fin_three, Matrix.submatrix,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- A rank-four embedded order of (positive trace-pairing) discriminant
`p²` has Gross plane determinants in `4p ℤ`. No primeness is required. -/
theorem area_multiple (p : ℕ) (B : Matrix Four Four ℝ)
    (hd : (traceGram B).det = (p : ℝ)^2)
    (hon : InSpan B 1)
    (hmul : ∀ a b, InSpan B a → InSpan B b → InSpan B (a*b))
    {a b : H} (ha : InSpan B a) (hb : InSpan B b) :
    ∃ k : ℤ, areaSq (gross a) (gross b) = (4 * p : ℝ) * (k : ℝ) := by
  have hq : ∀ j : Four, InSpan B (![1,a,b,a*b] j) := by
    intro j
    fin_cases j
    · exact hon
    · exact ha
    · exact hb
    · exact hmul a b ha hb
  obtain ⟨N, hN⟩ := columns_factor B _ hq
  rw [traceGram_det] at hd
  have hcases : 4 * B.det = (p : ℝ) ∨ 4 * B.det = -(p : ℝ) := by
    have hprod : (4*B.det - p) * (4*B.det + p) = 0 := by nlinarith [hd]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [gross_area_frame, hN, Matrix.det_mul, ← Int.cast_det]
  rcases hcases with h | h
  · refine ⟨N.det, ?_⟩
    linear_combination 4 * (N.det : ℝ) * h
  · refine ⟨-N.det, ?_⟩
    rw [Int.cast_neg]
    linear_combination 4 * (N.det : ℝ) * h

end

end GrossCrossings.GrossModel
