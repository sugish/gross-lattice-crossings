import GrossCrossings.Directional.CubicBox

/-! # A diagonal upper bound forces the whole box

For a positive definite ternary Gram matrix with determinant one,
the upper bounds on the three diagonal entries imply lower bounds on the
two-dimensional principal minors. We use only positivity of the diagonal
entries and nonnegativity of the principal minors of size two.
-/

namespace GrossCrossings.Directional.CubicBox

private theorem principal_bounds {a b c x y z h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1+h) (hb' : b ≤ 1+h) (hc' : c ≤ 1+h)
    (hm : x^2 ≤ a*b)
    (hd : a*b*c - a*z^2 - b*y^2 - c*x^2 + 2*x*y*z = 1) :
    |a - 1| ≤ 2*h ∧ |x| ≤ Real.sqrt (4*h) := by
  have hminor := sub_nonneg.mpr hm
  have hl : 1 ≤ c*(a*b - x^2) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [← hd]
    linarith only [sq_nonneg (a*z - x*y), mul_nonneg hminor (sq_nonneg y)]
  have hm' : 1 - h ≤ a*b - x^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1+h by linarith only [h0])).mp
    linarith only [hl, mul_le_mul_of_nonneg_right hc' hminor, sq_nonneg h]
  constructor
  · have hlo : 1 - 2*h ≤ a := by
      apply (mul_le_mul_iff_left₀ (show 0 < 1+h by linarith only [h0])).mp
      linarith only [hm', mul_le_mul_of_nonneg_left hb' ha.le, sq_nonneg x, sq_nonneg h]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [ha', h0]⟩
  · have hsq : x^2 ≤ 4*h := by
      have hprod := mul_le_mul ha' hb' hb.le (ha.le.trans ha')
      linarith only [hm', hprod, mul_le_mul_of_nonneg_right h1 h0]
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

theorem box_of_diag_upper {G : Mat} {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hs : ∀ i j, G i j = G j i) (hd : G.det = 1)
    (hp : ∀ i, 0 < G i i) (hm : ∀ i j, i ≠ j → (G i j)^2 ≤ G i i * G j j)
    (hu : ∀ i, G i i ≤ 1+h) : Box (4*h) G := by
  rw [Matrix.det_fin_three, hs 1 0, hs 2 0, hs 2 1] at hd
  have hA := principal_bounds (y := G 0 2) (z := G 1 2)
    h0 h1 (hp 0) (hp 1) (hu 0) (hu 1) (hu 2) (hm 0 1 (by decide)) (by linarith only [hd])
  have hB := principal_bounds (y := G 0 1) (z := G 0 2)
    h0 h1 (hp 1) (hp 2) (hu 1) (hu 2) (hu 0) (hm 1 2 (by decide)) (by linarith only [hd])
  have hC := principal_bounds (y := G 1 2) (z := G 0 1)
    h0 h1 (hp 2) (hp 0) (hu 2) (hu 0) (hu 1) (hm 2 0 (by decide))
      (by rw [hs 2 0]; linarith only [hd])
  constructor
  · intro i
    have hh : 2*h ≤ 4*h := by linarith only [h0]
    fin_cases i
    · exact hA.1.trans hh
    · exact hB.1.trans hh
    · exact hC.1.trans hh
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    · exact hA.2
    · rw [hs]; exact hC.2
    · rw [hs]; exact hA.2
    · exact hB.2
    · exact hC.2
    · rw [hs]; exact hB.2

theorem inverse_box_of_diag_upper {G : Mat} {h : ℝ} (h0 : 0 ≤ h) (h1 : 4*h ≤ 1)
    (hs : ∀ i j, G i j = G j i) (hd : G.det = 1)
    (hp : ∀ i, 0 < G i i) (hm : ∀ i j, i ≠ j → (G i j)^2 ≤ G i i * G j j)
    (hu : ∀ i, G i i ≤ 1+h) : Box (36*h) G⁻¹ := by
  rw [show 36*h = 9*(4*h) by ring]
  exact inverse_box (by linarith) h1 (box_of_diag_upper h0 (by linarith) hs hd hp hm hu) hd

end GrossCrossings.Directional.CubicBox
