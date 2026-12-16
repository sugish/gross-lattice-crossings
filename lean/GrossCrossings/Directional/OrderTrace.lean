import GrossCrossings.Directional.OrderColumns

/-!
# Trace pairing of the four generators

The six independent inner products of the pure triple determine
the reduced trace matrix explicitly. The integer polynomial identities
for its determinant and the projected Gram matrix use no positivity.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram
noncomputable section

private def traceTable (k a b c x y : ℤ) : Matrix Four Four ℤ :=
  !![2, y, x, b;
     y, 2*c*k, x*y-k*b, b*y-c*x;
     x, x*y-k*b, 2*a*k, b*x-a*y;
     b, b*y-c*x, b*x-a*y, 2*a*c]

private theorem projected_table (k a b c x y : ℤ) :
    integralGram (traceTable k a b c x y) = (polar k a b c x y).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralGram, traceTable, polar, Matrix.adjugate_fin_three] <;> ring

set_option maxHeartbeats 900000 in
private theorem det_table (k a b c x y : ℤ) :
    4 * (traceTable k a b c x y).det = (polar k a b c x y).det ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply]
  let D (r s t u v w i j l : ℤ) := r*v*l-r*w*j-s*u*l+s*w*i+t*u*j-t*v*i
  let U := 2*c*k
  let V := 2*a*k
  let W := 2*a*c
  let F := x*y-k*b
  let G := b*x-a*y
  let H := b*y-c*x
  change 4 * ((-1:ℤ)^0 * 2 * D U F H F V G H G W +
    ((-1:ℤ)^1 * y * D y F H x V G b G W +
    ((-1:ℤ)^2 * x * D y U H x F G b H W +
    ((-1:ℤ)^3 * b * D y U F x F V b H G + 0)))) =
    (D (2*a) b x b (2*c) y x y (2*k)) ^ 2
  dsimp [D, U, V, W, F, G, H]
  ring

set_option maxHeartbeats 1500000 in
private theorem trace_table {k a b c x y : ℤ} {u v w : H}
    (hu : u.re = 0) (hv : v.re = 0) (hw : w.re = 0)
    (huu : Quaternion.normSq u = ((polar k a b c x y).adjugate 0 0 : ℝ))
    (hvv : Quaternion.normSq v = ((polar k a b c x y).adjugate 1 1 : ℝ))
    (hww : Quaternion.normSq w = ((polar k a b c x y).adjugate 2 2 : ℝ))
    (huv : (u * v).re = -((polar k a b c x y).adjugate 0 1 : ℝ))
    (hvw : (v * w).re = -((polar k a b c x y).adjugate 1 2 : ℝ))
    (hwu : (w * u).re = -((polar k a b c x y).adjugate 2 0 : ℝ)) :
    (traceTable k a b c x y).map (fun z => (z : ℝ)) =
      traceGram (columns (generators (polar k a b c x y) u v w)) := by
  simp [Quaternion.normSq_def', Quaternion.re_mul, hu, hv, hw,
    polar, Matrix.adjugate_fin_three] at huu hvv hww huv hvw hwu
  ext i j
  rw [traceGram_columns]
  fin_cases i <;> fin_cases j <;>
    simp [traceTable, generators, polar, Quaternion.re_mul, hu, hv, hw, smul_eq_mul] <;>
    first | rfl | linarith only [huu, hvv, hww, huv, hvw, hwu]

/-- Integral trace data from the three real parts, three norms and
three multiplication relations of the oriented quaternion triple. -/
theorem order_trace {p : ℕ} {k a b c x y : ℤ}
    (hd : (polar k a b c x y).det = 2 * (p : ℤ)) {u v w : H} :
    let M := polar k a b c x y
    let G := M.adjugate
    u.re = 0 → v.re = 0 → w.re = 0 →
    Quaternion.normSq u = (G 0 0 : ℝ) →
    Quaternion.normSq v = (G 1 1 : ℝ) →
    Quaternion.normSq w = (G 2 2 : ℝ) →
    u*v = (↑(-(G 0 1 : ℝ)) : H) +
      (M 2 0 : ℝ) • u + (M 2 1 : ℝ) • v + (M 2 2 : ℝ) • w →
    v*w = (↑(-(G 1 2 : ℝ)) : H) +
      (M 0 0 : ℝ) • u + (M 0 1 : ℝ) • v + (M 0 2 : ℝ) • w →
    w*u = (↑(-(G 2 0 : ℝ)) : H) +
      (M 1 0 : ℝ) • u + (M 1 1 : ℝ) • v + (M 1 2 : ℝ) • w →
    ∃ T : Matrix Four Four ℤ,
      T.map (fun z => (z : ℝ)) = traceGram (columns (generators M u v w)) ∧
      T.det = (p : ℤ) ^ 2 ∧ integralGram T = G := by
  intro M G hu hv hw huu hvv hww huv hvw hwu
  refine ⟨traceTable k a b c x y, ?_, ?_, projected_table k a b c x y⟩
  · apply trace_table hu hv hw huu hvv hww
    · rw [huv]
      simp [hu, hv, hw, M, G]
    · rw [hvw]
      simp [hu, hv, hw, M, G]
    · rw [hwu]
      simp [hu, hv, hw, M, G]
  · have h := det_table k a b c x y
    rw [hd] at h
    linarith only [h]

end
end GrossCrossings.Directional.GrossBridge
