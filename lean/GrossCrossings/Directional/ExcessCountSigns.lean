import GrossCrossings.Directional.ExcessCountChoice
import Mathlib.Data.Set.Card

/-!
# Sign multiplicity for a fixed plane and marked line

Every completion has two independent sign choices. Strict shear for just
one completion excludes any further pair, even for the closed test.
-/

namespace GrossCrossings.Directional.ExcessCount

open scoped RealInnerProductSpace
open Module

noncomputable section

variable {M : Submodule ℤ V} {u v x y : V}

def line (u : V) := Submodule.span ℝ {u}

theorem self_line (u : V) : u ∈ line u := Submodule.subset_span (by simp)

theorem line_neg (u : V) : line (-u) = line u := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((line u).neg_mem (self_line _)))
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    change u ∈ line (-u)
    simpa only [neg_neg] using (line (-u)).neg_mem (self_line _)

theorem same_length (hu : Generator M u) (hx : Generator M x) (he : line x = line u) :
    ‖x‖ = ‖u‖ := by
  have hx' := self_line x
  have hu' := self_line u
  rw [he] at hx'
  rw [← he] at hu'
  exact le_antisymm (hx.2.2 _ hu.1 hu.2.1 hu') (hu.2.2 _ hx.1 hx.2.1 hx')

theorem same_generator (hu : Generator M u) (hx : Generator M x) (he : line x = line u) :
    x = u ∨ x = -u := by
  have h := same_length hu hx he
  have hx' := self_line x
  rw [he] at hx'
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx'
  rw [norm_smul,Real.norm_eq_abs] at h
  have ha : |a| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu.2.1)
    (h.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with rfl | rfl <;> simp

theorem Completion.neg_left (H : Completion M u v) : Completion M (-u) v := by
  refine ⟨M.neg_mem H.first,H.second,?_,?_,by simpa using H.shorter,?_⟩
  · apply LinearIndependent.pair_iff.mpr
    intro a b h
    rw [smul_neg,← neg_smul] at h
    simpa using LinearIndependent.pair_iff.mp H.indep _ _ h
  · apply le_antisymm
    · rw [H.generates]
      apply Submodule.span_le.mpr
      exact Set.insert_subset (by
        simpa using (Submodule.span ℤ {(-u),v}).neg_mem (Submodule.subset_span (by simp : -u ∈ ({-u,v} : Set V))))
        (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))
    · exact Submodule.span_le.mpr
        (Set.insert_subset (M.neg_mem H.first) (Set.singleton_subset_iff.mpr H.second))
  · simpa only [inner_neg_left,abs_neg,norm_neg] using H.reduced

theorem Completion.neg_right (H : Completion M u v) : Completion M u (-v) := by
  refine ⟨H.first,M.neg_mem H.second,?_,?_,by simpa using H.shorter,?_⟩
  · apply LinearIndependent.pair_iff.mpr
    intro a b h
    rw [smul_neg,← neg_smul] at h
    simpa using LinearIndependent.pair_iff.mp H.indep _ _ h
  · apply le_antisymm
    · rw [H.generates]
      apply Submodule.span_le.mpr
      exact Set.insert_subset (Submodule.subset_span (by simp))
        (Set.singleton_subset_iff.mpr (by
          simpa using (Submodule.span ℤ {u,-v}).neg_mem (Submodule.subset_span (by simp : -v ∈ ({u,-v} : Set V)))))
    · exact Submodule.span_le.mpr
        (Set.insert_subset H.first (Set.singleton_subset_iff.mpr (M.neg_mem H.second)))
  · simpa only [inner_neg_right,abs_neg] using H.reduced

theorem Completion.unique_right (H : Completion M u v)
    (h : 2 * |⟪u,v⟫| < ‖u‖ ^ 2) (H' : Completion M u y) : y = v ∨ y = -v := by
  have he : height u y = height u v := le_antisymm (H'.minHeight H.second H.indep)
    (H.minHeight H'.second H'.indep)
  have hr := H'.reduced
  obtain ⟨m,n,rfl⟩ := H.coords H'.second
  rw [height_comb H.generator.2.1] at he
  have hn : |(n:ℝ)| = 1 := mul_right_cancel₀ (height_pos H.indep).ne'
    (he.trans (one_mul _).symm)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hr
  have hm : m = 0 := by
    by_contra hne
    have hlo : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h₁ := abs_sub ((m:ℝ)*‖u‖^2 + (n:ℝ)*⟪u,v⟫) ((n:ℝ)*⟪u,v⟫)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (sq_nonneg ‖u‖),abs_mul,hn,one_mul] at h₁
    linarith only [h₁,hr,h,mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖u‖)]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with hn | hn <;> simp [hm,hn]

theorem Completion.signs (H : Completion M u v)
    (h : 2 * |⟪u,v⟫| < ‖u‖ ^ 2) (H' : Completion M x y) (he : line x = line u) :
    (x = u ∨ x = -u) ∧ (y = v ∨ y = -v) := by
  have hx := same_generator H.generator H'.generator he
  refine ⟨hx,?_⟩
  rcases hx with rfl | rfl
  · exact H.unique_right h H'
  · exact H.neg_left.unique_right (by simpa [inner_neg_left] using h) H'

theorem ne_opposite (hu : u ≠ 0) : u ≠ -u := by
  intro he
  have hh : ⟪u,u⟫ = ⟪-u,u⟫ := congrArg (fun x : V => ⟪x,u⟫) he
  rw [inner_neg_left,real_inner_self_eq_norm_sq] at hh
  linarith only [hh,pow_pos (norm_pos_iff.mpr hu) 2]

theorem four_signs (hu : u ≠ 0) (hv : v ≠ 0) :
    (({u,-u} : Set V) ×ˢ ({v,-v} : Set V)).ncard = 4 := by
  rw [Set.ncard_prod, Set.ncard_pair (ne_opposite hu), Set.ncard_pair (ne_opposite hv)]

end

end GrossCrossings.Directional.ExcessCount
