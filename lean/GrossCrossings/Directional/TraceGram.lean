import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A trace identity from two marked binary Gram matrices

Columns of V and W are the marked vectors. Their ordinary Gram matrices
and their Gram matrices for adj(C) determine the trace of C, even when C
is singular. Recovering a missing ordinary Gram entry uses a separate
nonzero-determinant hypothesis.
-/

namespace GrossCrossings.Directional.TraceGram

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev MQ := Matrix (Fin 2) (Fin 2) ℚ

def binary (a b u : ℤ) : M := !![a,u;u,b]
def ordinary (V : M) : M := Vᵀ * V
def weighted (C V : M) : M := Vᵀ * C.adjugate * V
def tr (C : M) : ℤ := C 0 0 + C 1 1

/-- The mixed coefficient of the two binary determinants. -/
def mixed (E G : M) : ℤ :=
  E 0 0 * G 1 1 + E 1 1 * G 0 0 - E 0 1 * G 1 0 - E 1 0 * G 0 1

theorem mixed_identity (C V : M) :
    mixed (ordinary V) (weighted C V) = V.det^2 * tr C := by
  simp only [mixed, ordinary, weighted, tr, det_fin_two, adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Matrix.cons_val]
  ring

theorem ordinary_det (V : M) : (ordinary V).det = V.det^2 := by
  rw [ordinary, det_mul, det_transpose, sq]

theorem weighted_det (C V : M) : (weighted C V).det = V.det^2 * C.det := by
  rw [weighted, det_mul, det_mul, det_transpose, det_adjugate, Fintype.card_fin,
    show (2:ℕ) - 1 = 1 by decide, pow_one]
  ring

variable {C D V W : M}

theorem trace_eq (hv : V.det ≠ 0) (he : ordinary V = ordinary W)
    (hg : weighted C V = weighted D W) : tr C = tr D := by
  have hd : V.det^2 = W.det^2 := by
    rw [← ordinary_det, he, ordinary_det]
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  rw [← mixed_identity, he, hg, mixed_identity, hd]

theorem trace_entries {a b u a' b' u' : ℤ} (hv : V.det ≠ 0)
    (he : ordinary V = ordinary W)
    (hg : weighted (binary a b u) V = weighted (binary a' b' u') W) :
    a+b = a'+b' := trace_eq hv he hg

private theorem first_pos (hv : V.det ≠ 0) : 0 < ordinary V 0 0 := by
  simp only [ordinary, mul_apply, Fin.sum_univ_two, transpose_apply]
  by_cases hx : V 0 0 = 0
  · have hy : V 1 0 ≠ 0 := by
      intro hy
      exact hv (by simp [det_fin_two,hx,hy])
    rw [hx, zero_mul, zero_add, ← sq]
    exact sq_pos_of_ne_zero hy
  · rw [← sq, ← sq]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem ordinary_eq_of_first_row (hv : V.det ≠ 0) (hc : C.det ≠ 0) (hd : C.det = D.det)
    (hg : weighted C V = weighted D W)
    (hf : ordinary V 0 0 = ordinary W 0 0) (hx : ordinary V 0 1 = ordinary W 0 1) :
    ordinary V = ordinary W := by
  have hdet : (ordinary V).det = (ordinary W).det := by
    rw [ordinary_det, ordinary_det]
    apply mul_right_cancel₀ hc
    rw [← weighted_det, hg, weighted_det, hd]
  have hy : ordinary V 1 0 = ordinary W 1 0 :=
    ((isSymm_transpose_mul_self V).apply 0 1).trans
      (hx.trans ((isSymm_transpose_mul_self W).apply 0 1).symm)
  have hz : ordinary V 1 1 = ordinary W 1 1 := by
    rw [det_fin_two, det_fin_two, ← hf, ← hx, ← hy] at hdet
    exact mul_left_cancel₀ (first_pos hv).ne' (by linear_combination hdet)
  ext i j
  fin_cases i <;> fin_cases j
  · exact hf
  · exact hx
  · exact hy
  · exact hz

theorem trace_eq_of_first_row (hv : V.det ≠ 0) (hc : C.det ≠ 0) (hd : C.det = D.det)
    (hg : weighted C V = weighted D W)
    (hf : ordinary V 0 0 = ordinary W 0 0) (hx : ordinary V 0 1 = ordinary W 0 1) :
    tr C = tr D :=
  trace_eq hv (ordinary_eq_of_first_row hv hc hd hg hf hx) hg

theorem trace_entries_of_first_row {a b u a' b' u' : ℤ}
    (hv : V.det ≠ 0) (hc : a*b - u^2 ≠ 0) (hd : a*b - u^2 = a'*b' - u'^2)
    (hg : weighted (binary a b u) V = weighted (binary a' b' u') W)
    (hf : ordinary V 0 0 = ordinary W 0 0) (hx : ordinary V 0 1 = ordinary W 0 1) :
    a+b = a'+b' := by
  have he (a b u : ℤ) : (binary a b u).det = a*b - u^2 := by
    simp [binary, det_fin_two, sq]
  apply trace_entries hv _ hg
  exact ordinary_eq_of_first_row hv (by rwa [he]) (by rwa [he, he]) hg hf hx

/-- At a singular common determinant the reduced data do not determine
the trace, even for symmetric matrices and two independent pairs. -/
theorem singular_example :
    ∃ C D V W : M, C.det = 0 ∧ D.det = 0 ∧ V.det ≠ 0 ∧ W.det ≠ 0 ∧
      weighted C V = weighted D W ∧ ordinary V 0 0 = ordinary W 0 0 ∧
      ordinary V 0 1 = ordinary W 0 1 ∧ tr C ≠ tr D := by
  refine ⟨binary 1 0 0, binary 4 0 0, binary 1 2 0, binary 1 1 0, ?_⟩
  simp only [weighted, ordinary, binary, tr, det_fin_two, adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Matrix.cons_val]
  decide

end GrossCrossings.Directional.TraceGram
