import GrossCrossings.Directional.GeometryShape

/-!
# Integral isometries of adjugate forms

The relation retains the integral change of basis. This lets us compose
reductions on both sides of a comparison and recover the original pair.
-/

open Matrix

namespace GrossCrossings.Directional

/-- An integral isometry between two Gross Gram matrices. -/
def Related (M N : Mat) : Prop :=
  ∃ R : Mat, IsUnit R.det ∧ N.adjugate = Rᵀ * M.adjugate * R

namespace Related

variable {M N P : Mat}

@[refl] theorem refl (M : Mat) : Related M M := by
  exact ⟨1, by simp, by simp⟩

@[symm] theorem symm (h : Related M N) : Related N M := by
  obtain ⟨R, hu, he⟩ := h
  refine ⟨R⁻¹, Matrix.isUnit_nonsing_inv_det R hu, ?_⟩
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_nonsing_inv R hu, transpose_one, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv R hu, Matrix.mul_one]

theorem trans (h : Related M N) (g : Related N P) : Related M P := by
  obtain ⟨R, hr, er⟩ := h
  obtain ⟨S, hs, es⟩ := g
  refine ⟨R * S, by rw [det_mul]; exact hr.mul hs, ?_⟩
  rw [es, er, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem count (h : Related M N) : count M = count N := by
  obtain ⟨R, hu, he⟩ := h
  exact count_eq_of_isometry hu he

/-- A congruence on polar matrices acts by the adjugate of the row
operation on Gross coordinates, in either orientation. -/
theorem polar_count {M N S : Mat} (hu : IsUnit S.det) (h : M = S*N*Sᵀ) :
    M.det = N.det ∧ Related M N := by
  have hs : S.det^2 = 1 := by
    rcases Int.isUnit_iff.mp hu with e|e <;> rw [e] <;> norm_num
  constructor
  · rw [h, det_mul, det_mul, det_transpose, mul_comm S.det, mul_assoc, ← sq, hs, mul_one]
  · apply Related.symm
    refine ⟨S.adjugate, ?_, ?_⟩
    · rw [det_adjugate, Fintype.card_fin, show (3:ℕ)-1 = 2 by decide, hs]
      exact isUnit_one
    · rw [h, adjugate_mul_distrib, adjugate_mul_distrib, ← adjugate_transpose,
        Matrix.mul_assoc]

local macro "check_polar_entries" : tactic =>
  `(tactic| (
    ext i j
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with hi|hi|hi <;> subst i <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with hj|hj|hj <;> subst j <;>
      simp only [polar, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
        Matrix.cons_val, Matrix.of_apply] <;> ring))

/-- Order the diagonal entries in the top block. -/
theorem swap01 (c k W b v u : ℤ) :
    (polar c b W k u v).det = (polar c k W b v u).det ∧
    Related (polar c b W k u v) (polar c k W b v u) := by
  apply Related.polar_count (S := !![0,1,0;1,0,0;0,0,1])
  · simp [det_fin_three]
  · check_polar_entries

/-- Exchange the distinguished axis with the first centered lift. -/
theorem swap12 (c k W b v u : ℤ) :
    (polar b k v c W u).det = (polar c k W b v u).det ∧
    Related (polar b k v c W u) (polar c k W b v u) := by
  apply Related.polar_count (S := !![1,0,0;0,0,1;0,1,0])
  · simp [det_fin_three]
  · check_polar_entries

/-- Move the lower Sylvester block to the top. -/
theorem swap02 (c k W b v u : ℤ) :
    (polar k c u b v W).det = (polar c k W b v u).det ∧
    Related (polar k c u b v W) (polar c k W b v u) := by
  apply Related.polar_count (S := !![0,0,1;0,1,0;1,0,0])
  · simp [det_fin_three]
  · check_polar_entries

/-- Choose the sign of the off-diagonal entry in the top block. -/
theorem flip0 (c k W b v u : ℤ) :
    (polar c k (-W) b (-v) u).det = (polar c k W b v u).det ∧
    Related (polar c k (-W) b (-v) u) (polar c k W b v u) := by
  apply Related.polar_count (S := !![-1,0,0;0,1,0;0,0,1])
  · simp [det_fin_three]
  · check_polar_entries

/-- Add r times row zero to row one and perform the matching column operation. -/
theorem shear01 (c k W b v u r : ℤ) :
    (polar c k (W+2*k*r) (b+W*r+k*r^2) v (u+r*v)).det = (polar c k W b v u).det ∧
    Related (polar c k (W+2*k*r) (b+W*r+k*r^2) v (u+r*v)) (polar c k W b v u) := by
  apply Related.polar_count (S := !![1,0,0;r,1,0;0,0,1])
  · simp [det_fin_three]
  · check_polar_entries

/-- A unit shear suffices for strict descent whenever the top block
fails the reduced bound. Its discriminant and the first diagonal
coefficient stay fixed. -/
theorem shorten01 {c k W b v u : ℤ} (hk : 0 < k) (hd : 0 < 4*k*b-W^2)
    (hw : k < W ∨ W < -k) :
    ∃ B w t : ℤ, 0 < B ∧ B < b ∧ 4*k*B-w^2 = 4*k*b-W^2 ∧
      (polar c k w B v t).det = (polar c k W b v u).det ∧
      Related (polar c k w B v t) (polar c k W b v u) := by
  obtain ⟨r,hr⟩ : ∃ r : ℤ, b+W*r+k*r^2 < b := by
    rcases hw with h|h
    · exact ⟨-1, by linarith only [h]⟩
    · exact ⟨1, by linarith only [h]⟩
  have he : 4*k*(b+W*r+k*r^2)-(W+2*k*r)^2 = 4*k*b-W^2 := by ring
  refine ⟨_, _, _, ?_, hr, he, Related.shear01 c k W b v u r⟩
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*k by omega)
  linarith only [he, hd, sq_nonneg (W+2*k*r)]

end Related
end GrossCrossings.Directional
