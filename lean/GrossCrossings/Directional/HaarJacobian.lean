import GrossCrossings.Directional.HaarChart

/-!
# The Jacobian of the first-column chart

For either sign of the first coordinate, one linear map has determinant
one. Applying it to each column of a block triangular frame preserves
the signed determinant of the transverse frame.
-/

namespace GrossCrossings.Directional.HaarChart

open MeasureTheory WindowBasis HaarGroup HaarCone
noncomputable section

variable {n : ℕ} [NeZero n]

/-- The sign in the first transverse coordinate restores orientation. -/
theorem scale_product {a : ℝ} (ha : a ≠ 0) :
    a * (∏ i : Fin n, scale a i) = 1 := by
  have hp : 0 < |a| := abs_pos.mpr ha
  have hprod : (∏ i : Fin n, if i = 0 then a / |a| else 1) = a / |a| := by simp
  unfold scale
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod,
    Real.rpow_neg hp.le, inv_pow, Real.rpow_inv_natCast_pow hp.le (NeZero.ne n)]
  calc
    a * (|a|⁻¹ * (a / |a|)) = a ^ 2 / |a| ^ 2 := by ring
    _ = 1 := by rw [sq_abs, div_self (pow_ne_zero _ ha)]

/-- The first input coordinate is the shear parameter. -/
def fibreLinear (x : E (n+1)) : E (n+1) →ₗ[ℝ] E (n+1) where
  toFun y := fibre x (y 0) (WithLp.toLp 2 (fun i : Fin n => y i.succ))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [fibre] <;> ring
  map_smul' r p := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [fibre] <;> ring

theorem fibreLinear_zero (x y : E (n+1)) :
    fibreLinear x y 0 = x 0 * y 0 := by simp [fibreLinear, fibre]

theorem fibreLinear_succ (x y : E (n+1)) (i : Fin n) :
    fibreLinear x y i.succ = x i.succ * y 0 + scale (x 0) i * y i.succ := by
  simp [fibreLinear, fibre]

/-- The full Jacobian, before taking absolute values. -/
theorem det_fibreLinear (x : E (n+1)) (hx : x 0 ≠ 0) :
    LinearMap.det (fibreLinear x) = 1 := by
  let f : Frame (n+1) := fibreLinear x ∘ ⇑(axes (n+1))
  have hdet : (matrix f).det = LinearMap.det (fibreLinear x) := by
    change (axes (n+1)).toBasis.det (fibreLinear x ∘ ⇑(axes (n+1)).toBasis) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  have h0 : matrix f 0 0 = x 0 := by
    simp [matrix_apply, f, fibreLinear_zero]
  have hs (i : Fin n) : matrix f 0 i.succ = 0 := by
    simp [matrix_apply, f, fibreLinear_zero]
  have hminor : (matrix f).submatrix Fin.succ Fin.succ = Matrix.diagonal (scale (x 0)) := by
    ext i j
    simp [Matrix.submatrix_apply, matrix_apply, f, fibreLinear_succ,
      Matrix.diagonal_apply]
  rw [← hdet, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hs, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, h0, Fin.succAbove_zero, hminor, Matrix.det_diagonal]
  exact scale_product hx

/-- Lebesgue measure is preserved for every nonzero first coordinate. -/
theorem fibre_volumePreserving (x : E (n+1)) (hx : x 0 ≠ 0) :
    MeasurePreserving (fun y : E (n+1) =>
      fibre x (y 0) (WithLp.toLp 2 (fun i : Fin n => y i.succ))) volume volume := by
  change MeasurePreserving (fibreLinear x) volume volume
  refine ⟨(fibreLinear x).continuous_of_finiteDimensional.measurable, ?_⟩
  have hd := det_fibreLinear x hx
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne one_ne_zero), hd]
  simp

/-- In the first-column chart the full determinant equals the transverse
determinant, with no dependence on the shear parameters. -/
theorem D_join (x : E (n+1)) (hx : x 0 ≠ 0) (u : Fin n → ℝ) (B : Frame n) :
    D (axes (n+1)) (join x u B) = D (axes n) B := by
  let g : Frame (n+1) := Fin.cons (axes (n+1) 0)
    (fun j => WithLp.toLp 2 (Fin.cons (u j) (fun i => B j i)))
  have hfg : join x u B = fibreLinear x ∘ g := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [join_zero]
      ext i
      refine Fin.cases ?_ (fun l => ?_) i <;>
        simp [g, fibreLinear_zero, fibreLinear_succ]
    · rw [join_succ]
      ext i
      refine Fin.cases ?_ (fun l => ?_) i <;>
        simp [g, fibreLinear_zero, fibreLinear_succ, fibre]
  rw [hfg, D, Module.Basis.det_comp, det_fibreLinear x hx, one_mul]
  change (matrix g).det = (matrix B).det
  have h0 : matrix g 0 0 = 1 := by simp [matrix_apply, g]
  have hs (i : Fin n) : matrix g i.succ 0 = 0 := by simp [matrix_apply, g]
  have hminor : (matrix g).submatrix Fin.succ Fin.succ = matrix B := by
    ext i j
    simp [Matrix.submatrix_apply, matrix_apply, g]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hs, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, h0, Fin.succAbove_zero, hminor]

end
end GrossCrossings.Directional.HaarChart
