import GrossCrossings.Directional.LensRoute41

/-! # Applying the same permutation to two joins in succession

Use the first half of the interval for the first join and the second
half for the second. At every time one of the two outputs is a diagonal
up to permutation.
-/

noncomputable section

namespace GrossCrossings.Directional.LensTwoRoute41

def left (s : unitInterval) : unitInterval :=
  ⟨min 1 (2 * (s : ℝ)), le_min zero_le_one (mul_nonneg (by norm_num) s.property.1),
    min_le_left _ _⟩

def right (s : unitInterval) : unitInterval :=
  ⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [s.property.2])⟩

theorem continuous_left : Continuous left :=
  (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _

theorem continuous_right : Continuous right :=
  (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

@[simp] theorem left_zero : left 0 = 0 := by
  apply Subtype.ext
  change min (1 : ℝ) (2 * 0) = 0
  norm_num

@[simp] theorem right_zero : right 0 = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (2 * 0 - 1) = 0
  norm_num

@[simp] theorem left_one : left 1 = 1 := by
  apply Subtype.ext
  change min (1 : ℝ) (2 * 1) = 1
  norm_num

@[simp] theorem right_one : right 1 = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (2 * 1 - 1) = 1
  norm_num

theorem endpoint (s : unitInterval) : right s = 0 ∨ left s = 1 := by
  rcases le_total (2 * (s : ℝ)) 1 with h | h
  · exact Or.inl (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))
  · exact Or.inr (Subtype.ext (min_eq_left h))

open LensWeightJoin41 LensJoinDim41 LensDiagonal41 LensRoute41

variable {t N : ℕ} {G : Type} [Fintype G] {σ : Equiv.Perm (Fin t)}

/-- Sequential application incurs the dimension cost of only one route. -/
theorem budget (A : Route N G σ) {u v : Fin N → G → ℝ} (hu : Valid u) (hv : Valid v)
    (s : unitInterval) :
    (∑ i, (dim (A.F u (left s) i) + dim (A.F v (right s) i))) ≤ dim u + dim v + 1 := by
  rw [Finset.sum_add_distrib]
  rcases endpoint s with hr | hl
  · simp only [hr, A.start v hv]
    exact (Nat.add_le_add (A.budget u hu _) (LensDiagonal41.sum_dim t hv)).trans_eq
      (Nat.add_right_comm _ _ _)
  · simp only [hl, A.stop u hu]
    have hp : (∑ i, dim (diag t u (σ i))) ≤ dim u :=
      (Equiv.sum_comp σ (fun i => dim (diag t u i))).trans_le (LensDiagonal41.sum_dim t hu)
    exact (Nat.add_le_add hp (A.budget v hv _)).trans_eq (Nat.add_assoc _ _ _).symm

#print axioms continuous_left
#print axioms continuous_right
#print axioms endpoint
#print axioms budget

end GrossCrossings.Directional.LensTwoRoute41
