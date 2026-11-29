import GrossCrossings.Plane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Converse to the plane determinant criterion for ternary Gross matrices. -/

namespace GrossCrossings.Reconstruction

open Matrix GrossCrossings.Plane

private def e (i : Fin 3) : Vec := Pi.single i 1

private theorem basis_cross (i : Fin 3) :
    ∃ x y : Vec, crossProduct x y = e i := by
  fin_cases i <;> first
    | exact ⟨e 1, e 2, by decide⟩
    | exact ⟨e 2, e 0, by decide⟩
    | exact ⟨e 0, e 1, by decide⟩

private theorem basis_add_cross {i j : Fin 3} (h : i ≠ j) :
    ∃ x y : Vec, crossProduct x y = e i + e j := by
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (h rfl)
    | exact ⟨e 2, e 0 - e 1, by decide⟩
    | exact ⟨e 1, e 2 - e 0, by decide⟩
    | exact ⟨e 0, e 1 - e 2, by decide⟩

/-- A symmetric integral ternary matrix of determinant `4p²` is the
adjugate of an even-diagonal integral matrix of determinant `2p` whenever
every two-vector plane Gram determinant is a multiple of `4p`. -/
theorem exists_even_adjugate (G : Mat) (p : ℤ) (hp : 0 < p) (hG : G.IsSymm)
    (hd : G.det = 4 * p^2)
    (hplanes : ∀ x y : Vec, 4*p ∣ G.toBilin' x x * G.toBilin' y y - (G.toBilin' x y)^2) :
    ∃ M : Mat, M.IsSymm ∧ (∀ i, Even (M i i)) ∧ M.det = 2*p ∧ M.adjugate = G := by
  have hq (x y : Vec) : 4*p ∣ G.adjugate.toBilin' (crossProduct x y) (crossProduct x y) := by
    rw [← gram_eq_adjugate G hG]
    exact hplanes x y
  have hdiag (i : Fin 3) : 4*p ∣ G.adjugate i i := by
    obtain ⟨x,y,h⟩ := basis_cross i
    simpa only [h, e, Matrix.toBilin'_single] using hq x y
  have hentry (i j : Fin 3) : 2*p ∣ G.adjugate i j := by
    obtain ⟨s, hs⟩ := hdiag i
    by_cases h : i = j
    · subst j
      exact ⟨2*s, by rw [hs]; ring⟩
    obtain ⟨t, ht⟩ := hdiag j
    obtain ⟨x,y,hxy⟩ := basis_add_cross h
    obtain ⟨u, hu⟩ := hq x y
    rw [hxy] at hu
    simp only [map_add, LinearMap.add_apply, e, Matrix.toBilin'_single] at hu
    rw [hG.adjugate.apply i j] at hu
    exact ⟨u-s-t, by linarith⟩
  choose M hM using hentry
  have hp₂ : 2*p ≠ 0 := by positivity
  have hscale : (2*p) • (M : Mat) = G.adjugate := by
    ext i j
    exact (hM i j).symm
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · ext i j
    apply mul_left_cancel₀ hp₂
    exact (hM j i).symm.trans ((hG.adjugate.apply i j).trans (hM i j))
  · intro i
    obtain ⟨k,hk⟩ := hdiag i
    refine ⟨k, mul_left_cancel₀ hp₂ ?_⟩
    rw [← hM, hk]
    ring
  · have h := (Matrix.det_smul (M : Mat) (2*p)).symm.trans
      ((congrArg Matrix.det hscale).trans (Matrix.det_adjugate G))
    rw [hd] at h
    norm_num at h
    apply mul_left_cancel₀ (pow_ne_zero 3 hp₂)
    calc (2*p)^3 * Matrix.det M = (4*p^2)^2 := h
      _ = (2*p)^3 * (2*p) := by ring
  · have h := (Matrix.adjugate_smul (2*p) (M : Mat)).symm.trans
      ((congrArg Matrix.adjugate hscale).trans (Matrix.adjugate_adjugate' G))
    rw [hd] at h
    ext i j
    have hij := congrArg (fun A : Mat => A i j) h
    norm_num at hij
    apply mul_left_cancel₀ (pow_ne_zero 2 hp₂)
    calc (2*p)^2 * Matrix.adjugate M i j = 4*p^2 * G i j := hij
      _ = (2*p)^2 * G i j := by ring

end GrossCrossings.Reconstruction
