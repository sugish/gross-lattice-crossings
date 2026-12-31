import GrossCrossings.Directional.LensSlices37
import GrossCrossings.Directional.LensJoinCut41
import GrossCrossings.Directional.LensJoinDim41
import Mathlib.Data.Fintype.Prod

/-!
# The equal-interval diagonal on a labelled join

Slice each ordered row-mass interval into its intersections with the equal
subintervals. Positive intersections are noncrossing. Subtracting one per
output from the count of occupied pairs bounds the sum of face dimensions.
-/

noncomputable section

namespace GrossCrossings.Directional.LensDiagonal41

open LensSlices37 LensWeightJoin41 LensIntervals41 LensJoinCut41 LensJoinDim41

variable {t : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

def lo (i : Fin t) : ℝ := (i.val : ℝ) / t

def hi (i : Fin t) : ℝ := ((i.val : ℝ) + 1) / t

private theorem denom_pos (i : Fin t) : 0 < (t : ℝ) :=
  Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)

theorem lo_nonneg (i : Fin t) : 0 ≤ lo i :=
  div_nonneg (Nat.cast_nonneg _) (denom_pos i).le

theorem lo_lt_hi (i : Fin t) : lo i < hi i :=
  (div_lt_div_iff_of_pos_right (denom_pos i)).mpr (lt_add_one _)

theorem hi_le_one (i : Fin t) : hi i ≤ 1 := by
  rw [hi, div_le_iff₀ (denom_pos i), one_mul]
  exact_mod_cast Nat.succ_le_of_lt i.isLt

theorem hi_le_lo {i j : Fin t} (h : i < j) : hi i ≤ lo j := by
  apply (div_le_div_iff_of_pos_right (denom_pos i)).mpr
  exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from h)

private theorem count (v : Finset ι) (u : Fin t → Finset ι) (l r : ι → ℝ)
    (hv : ∀ i j, i < j → r i ≤ l j) (hn : ∀ k, (u k).Nonempty)
    (hs : ∀ k j, j ∈ u k → j ∈ v ∧ l j < hi k ∧ lo k < r j) :
    (∑ k, ((u k).card - 1)) ≤ v.card - 1 := by
  let s : Finset (ι × Fin t) := Finset.univ.filter fun a => a.1 ∈ u a.2
  have occ (a : ι × Fin t) (ha : a ∈ s) := hs a.2 a.1 (Finset.mem_filter.mp ha).2
  have hnc : Noncrossing s :=
    noncrossing_of_intervals l r lo hi s hv (fun _ _ h => hi_le_lo h) fun a ha => (occ a ha).2
  have hin : ∀ a ∈ s, a.1 ∈ v ∧ a.2 ∈ Finset.univ :=
    fun a ha => ⟨(occ a ha).1, Finset.mem_univ _⟩
  have he (k : Fin t) : outputSupport s id k = u k := by
    ext j
    simp [outputSupport, s]
  have hc : ∀ k ∈ Finset.univ, (outputSupport s id k).Nonempty := by
    intro k _
    rw [he]
    exact hn k
  simpa only [totalDim, he] using ordinary_dim_le hin hnc hc rfl

variable {G : Type*} [Fintype G] {w w' : ι → G → ℝ}

/-- Output `i` of the equal-interval diagonal. -/
def diag (t : ℕ) (w : ι → G → ℝ) (i : Fin t) : ι → G → ℝ :=
  cut w (lo i) (hi i)

theorem valid_diag (hw : Valid w) (i : Fin t) : Valid (diag t w i) :=
  valid_cut hw (lo_nonneg i) (lo_lt_hi i) (hi_le_one i)

theorem continuous_diag {X : Type*} [TopologicalSpace X] {w : X → ι → G → ℝ}
    (hw : Continuous w) (i : Fin t) : Continuous (fun x => diag t (w x) i) :=
  continuous_cut hw (continuous_const (y := lo i)) (continuous_const (y := hi i))
    (fun _ => lo_lt_hi i)

theorem continuous_diag_all (t : ℕ) : Continuous (diag (ι := ι) (G := G) t) :=
  continuous_pi fun i => continuous_diag continuous_id i

theorem diag_equiv (τ : Equiv.Perm G) (he : ∀ j g, w' j (τ g) = w j g)
    (i : Fin t) (j : ι) (g : G) : diag t w' i j (τ g) = diag t w i j g :=
  cut_equiv τ he (lo i) (hi i) j g

theorem active_diag (hw : Valid w) (i : Fin t) (j : ι) (hj : j ∈ active (diag t w i)) :
    j ∈ active w ∧ before (mass w) j < hi i ∧ lo i < after (mass w) j := by
  have hm := mem_active.mp hj
  rw [diag, sum_cut hw, lt_div_iff₀ (sub_pos.mpr (lo_lt_hi i)), zero_mul] at hm
  exact ⟨mem_active.mpr (hm.trans_le (overlap_le (mass_nonneg hw j) _ _)), overlap_pos hm⟩

/-- The sum is empty at `t = 0`; every individual cut has positive length
because its index belongs to `Fin t`. -/
theorem sum_dim (t : ℕ) (hw : Valid w) :
    (∑ i, dim (diag t w i)) ≤ dim w :=
  count (active w) (fun i : Fin t => active (diag t w i))
    (before (mass w)) (after (mass w))
    (fun _ _ h => after_le_before (mass_nonneg hw) h)
    (fun i => active_nonempty (valid_diag hw i)) (active_diag hw)

#print axioms valid_diag
#print axioms continuous_diag
#print axioms diag_equiv
#print axioms sum_dim

end GrossCrossings.Directional.LensDiagonal41
