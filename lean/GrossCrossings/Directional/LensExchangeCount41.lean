import GrossCrossings.Directional.LensJoinDim41
import GrossCrossings.Directional.LensIntervals41
import GrossCrossings.Directional.LensSlices37
import Mathlib.Data.Fintype.Prod

/-!
# Dimensions of join weights obtained by merging ordered slices

Each active output slot must meet a slice assigned to that output in
positive length. The assignment may merge nonconsecutive slices.
-/

namespace GrossCrossings.Directional.LensExchangeCount41

open Finset LensWeightJoin41 LensJoinDim41 LensIntervals41

variable {ι G : Type*} [Fintype ι] [LinearOrder ι] [Fintype G]

/-- The sum of dimensions increases by at most the number of extra slices. -/
theorem dim_le_of_extra {J O : Type*} [Fintype J] [LinearOrder J] [Fintype O]
    {extra : ℕ} {w : ι → G → ℝ} {out : O → ι → G → ℝ}
    (hw : Valid w) (ho : ∀ o, Valid (out o))
    (L U : J → ℝ) (assign : J → O)
    (hord : ∀ j j', j < j' → U j ≤ L j')
    (hs : ∀ o i, 0 < ∑ g, out o i g →
      ∃ j, assign j = o ∧ 0 < overlap (fun i => ∑ g, w i g) (L j) (U j) i)
    (hcard : Fintype.card J ≤ Fintype.card O + extra) :
    ∑ o, dim (out o) ≤ dim w + extra := by
  classical
  let v : ι → ℝ := fun i => ∑ g, w i g
  have hv (i : ι) : 0 ≤ v i := sum_nonneg fun g _ => hw.nonneg i g
  let s : Finset (ι × J) := univ.filter fun a => 0 < overlap v (L a.2) (U a.2) a.1
  have hin : ∀ a ∈ s, a.1 ∈ active w ∧ a.2 ∈ (univ : Finset J) := by
    intro a ha
    refine ⟨mem_active.mpr ?_, mem_univ _⟩
    exact (mem_filter.mp ha).2.trans_le (overlap_le (hv a.1) _ _)
  have hcross := LensSlices37.noncrossing_of_intervals (before v) (after v) L U s
    (fun _ _ h => after_le_before hv h) hord (fun _ ha => overlap_pos (mem_filter.mp ha).2)
  have hsub (o : O) : active (out o) ⊆ LensSlices37.outputSupport s assign o := by
    intro i hi
    obtain ⟨j, hj, hpos⟩ := hs o i (mem_active.mp hi)
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hpos⟩, hj⟩, rfl⟩
  have hc (o : O) (_ : o ∈ (univ : Finset O)) :
      (LensSlices37.outputSupport s assign o).Nonempty :=
    (active_nonempty (ho o)).mono (hsub o)
  calc
    _ ≤ LensSlices37.totalDim s assign univ :=
      sum_le_sum (fun o _ => Nat.sub_le_sub_right (card_le_card (hsub o)) 1)
    _ ≤ _ := LensSlices37.dim_le_of_extra hin hcross hc (by simpa only [card_univ] using hcard)

variable {t : ℕ} {w : ι → G → ℝ} {out : Fin t → ι → G → ℝ}

/-- Assigning one extra slice, as in an adjacent exchange, costs at most one dimension. -/
theorem exchange_dim_le (hw : Valid w) (ho : ∀ o, Valid (out o))
    (L U : Fin (t + 1) → ℝ) (assign : Fin (t + 1) → Fin t)
    (hord : ∀ j j', j < j' → U j ≤ L j')
    (hs : ∀ o i, 0 < ∑ g, out o i g →
      ∃ j, assign j = o ∧ 0 < overlap (fun i => ∑ g, w i g) (L j) (U j) i) :
    ∑ o, dim (out o) ≤ dim w + 1 :=
  dim_le_of_extra hw ho L U assign hord hs (by simp)

/-- The same estimate when the overlap witness is supplied for each positive label. -/
theorem exchange_dim_le_of_pos (hw : Valid w) (ho : ∀ o, Valid (out o))
    (L U : Fin (t + 1) → ℝ) (assign : Fin (t + 1) → Fin t)
    (hord : ∀ j j', j < j' → U j ≤ L j')
    (hs : ∀ o i g, 0 < out o i g →
      ∃ j, assign j = o ∧ 0 < overlap (fun i => ∑ g, w i g) (L j) (U j) i) :
    ∑ o, dim (out o) ≤ dim w + 1 := by
  apply exchange_dim_le hw ho L U assign hord
  intro o i h
  by_contra he
  exact h.not_ge (sum_nonpos fun g _ => le_of_not_gt fun hg => he (hs o i g hg))

#print axioms dim_le_of_extra
#print axioms exchange_dim_le
#print axioms exchange_dim_le_of_pos

end GrossCrossings.Directional.LensExchangeCount41
