import GrossCrossings.Directional.HaarChart

/-!
# Right multiplication in the first-column chart

A matrix fixing the first coordinate vector fixes the first column,
acts affinely on the row coordinate, and acts on the right on the lower
dimensional frame. All formulas below are exact algebraic identities.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarRight

open HaarChart HaarUnfold WindowBasis

variable {n : ℕ} [NeZero n]

theorem fibre_zero (x : E (n+1)) (u : ℝ) (y : E n) : fibre x u y 0 = x 0 * u := by
  simp [fibre]

theorem fibre_succ (x : E (n+1)) (u : ℝ) (y : E n) (i : Fin n) :
    fibre x u y i.succ = x i.succ * u + scale (x 0) i * y i := by
  simp [fibre]

/-- Right multiplication by the block matrix [[1,z],[0,γ]]. No
assumption about the sign of the first entry is required. -/
theorem join_mul {g P : G (n+1)} {h γ : G n} {x : E (n+1)} {u z : Fin n → ℝ}
    (hg : columns g = join x u (columns h))
    (h00 : P 0 0 = 1)
    (h10 : ∀ i : Fin n, P i.succ 0 = 0)
    (h01 : ∀ j : Fin n, P 0 j.succ = z j)
    (h11 : ∀ i j : Fin n, P i.succ j.succ = γ i j) :
    columns (g * P) = join x (z + Matrix.vecMul u γ.val) (columns (h * γ)) := by
  have he (i j : Fin (n+1)) : g i j = join x u (columns h) j i := by
    change columns g j i = _
    rw [hg]
  have hc (i : Fin (n+1)) : g i 0 = x i := by rw [he,join_zero]
  have hr (j : Fin n) : g 0 j.succ = x 0 * u j := by
    rw [he,join_succ,fibre_zero]
  have hm (i j : Fin n) :
      g i.succ j.succ = x i.succ * u j + scale (x 0) i * h i j := by
    rw [he,join_succ,fibre_succ]
    rfl
  ext j i
  cases j using Fin.cases with
  | zero =>
    rw [join_zero]
    change (g.val * P.val) i 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [h00,h10,hc]
  | succ j =>
    rw [join_succ]
    cases i using Fin.cases with
    | zero =>
      rw [fibre_zero]
      change (g.val * P.val) 0 j.succ = x 0 * (z j + ∑ k, u k * γ k j)
      rw [Matrix.mul_apply,Fin.sum_univ_succ,hc,h01,mul_add,Finset.mul_sum]
      simp only [hr,h11,mul_assoc]
    | succ i =>
      rw [fibre_succ]
      change (g.val * P.val) i.succ j.succ =
        x i.succ * (z j + ∑ k, u k * γ k j) + scale (x 0) i * (h.val * γ.val) i j
      rw [Matrix.mul_apply,Fin.sum_univ_succ,hc,h01,Matrix.mul_apply,mul_add,
        Finset.mul_sum,Finset.mul_sum,add_assoc,← Finset.sum_add_distrib]
      simp only [hm,h11,add_mul,mul_assoc]

end GrossCrossings.Directional.HaarRight
