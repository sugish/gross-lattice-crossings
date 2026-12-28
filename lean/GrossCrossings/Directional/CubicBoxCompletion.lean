import GrossCrossings.Directional.CubicBox
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Closing the last diagonal coordinate

The determinant determines the third diagonal entry. The first two
diagonal entries and all six off-diagonal entries are enough to bound
the distance from the cubic shape. The input matrix is normalized to
determinant one. No symmetry hypothesis is needed for these estimates.
-/

namespace GrossCrossings.Directional.CubicBox

variable {h : ℝ} {M : Mat}

theorem complete_box (h0 : 0 ≤ h) (h1 : 8*h ≤ 1) (hd : M.det = 1)
    (ha : |M 0 0 - 1| ≤ h) (hb : |M 1 1 - 1| ≤ h)
    (ho : ∀ i j, i ≠ j → |M i j| ≤ Real.sqrt h) : Box (20*h) M := by
  let A : Mat := Matrix.of fun i j => if i = 2 ∧ j = 2 then (1 : ℝ) else M i j
  have hA : Box h A := by
    constructor
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · change |(1 : ℝ) - 1| ≤ h
        simpa only [sub_self, abs_zero] using h0
    · intro i j hij
      have hn : ¬(i = 2 ∧ j = 2) := fun q => hij (q.1.trans q.2.symm)
      simpa only [A, Matrix.of_apply, if_neg hn] using ho i j hij
  obtain ⟨d, o⟩ := cofactor_bounds h0 (by linarith only [h1]) hA
  have hdA : (1 : ℝ)/2 ≤ A.adjugate 2 2 := by
    linarith only [(abs_le.mp (d 2)).1, h1]
  have hc (i : Fin 3) (hi : i ≠ 2) : |M 2 i * A.adjugate i 2| ≤ 3*h := by
    rw [abs_mul]
    calc
      _ ≤ Real.sqrt h * (3 * Real.sqrt h) :=
        mul_le_mul (ho 2 i hi.symm) (o i 2 hi) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = 3*h := by rw [mul_left_comm, Real.mul_self_sqrt h0]
  have he : A.adjugate 2 2 * (M 2 2 - 1) =
      1 - A.adjugate 2 2 - M 2 0 * A.adjugate 0 2 - M 2 1 * A.adjugate 1 2 := by
    rw [Matrix.det_fin_three] at hd
    rw [Matrix.adjugate_fin_three]
    simp [A, Matrix.of_apply]
    linarith only [hd]
  have hl : |M 2 2 - 1| ≤ 20*h := by
    have hp : |A.adjugate 2 2 * (M 2 2 - 1)| ≤ 10*h := by
      rw [he]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_sub _ _) (hc 1 (by decide))).trans ?_
      rw [abs_sub_comm (1 : ℝ)]
      linarith only [d 2, hc 0 (by decide)]
    rw [abs_mul, abs_of_nonneg (by linarith only [hdA] : 0 ≤ A.adjugate 2 2)] at hp
    linarith only [hp, mul_le_mul_of_nonneg_right hdA (abs_nonneg (M 2 2 - 1))]
  have hh : h ≤ 20*h := by linarith
  constructor
  · intro i
    fin_cases i
    · exact ha.trans hh
    · exact hb.trans hh
    · exact hl
  · intro i j hij
    exact (ho i j hij).trans (Real.sqrt_le_sqrt hh)

theorem completed_bounds (h0 : 0 ≤ h) (h1 : 20*h ≤ 1) (hd : M.det = 1)
    (ha : |M 0 0 - 1| ≤ h) (hb : |M 1 1 - 1| ≤ h)
    (ho : ∀ i j, i ≠ j → |M i j| ≤ Real.sqrt h) :
    (∀ i, |M.adjugate i i - 1| ≤ 80*h) ∧
    (∀ i j, i ≠ j → |M.adjugate i j| ≤ 3 * Real.sqrt (20*h)) := by
  have hm := complete_box h0 (by linarith) hd ha hb ho
  obtain ⟨d, o⟩ := cofactor_bounds (by linarith : 0 ≤ 20*h) h1 hm
  exact ⟨fun i => by linarith only [d i], o⟩

theorem log_length_bound {r : ℝ} (hr : 0 < r)
    (hv : ∃ i, r^2 ≤ M.adjugate i i)
    (h0 : 0 ≤ h) (h1 : 20*h ≤ 1) (hd : M.det = 1)
    (ha : |M 0 0 - 1| ≤ h) (hb : |M 1 1 - 1| ≤ h)
    (ho : ∀ i j, i ≠ j → |M i j| ≤ Real.sqrt h) : 3 * Real.log r ≤ 120*h := by
  obtain ⟨i, hi⟩ := hv
  have hu := (abs_le.mp ((completed_bounds h0 h1 hd ha hb ho).1 i)).2
  have hl := Real.log_le_sub_one_of_pos (pow_pos hr 2)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith only [hi, hl, hu]

end GrossCrossings.Directional.CubicBox
