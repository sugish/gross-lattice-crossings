import GrossCrossings.Directional.LensBinary44

/-! # Finite folds of pairwise separated representatives

The partial fold over a finite set remains separated from every unused
label. A function taking binary folds to sums therefore takes the full
fold to the sum of the individual values, including for an empty index.
-/

namespace GrossCrossings.Directional.LensFoldSum44

open LensSphere31 LensBased44 LensBinary44

variable {p N m n s : ℕ} [Fintype (C p)] {A : Type*} [AddCommMonoid A]
  (c : Rep p N m n s → A) (h0 : c (base p N m n s) = 0)
  (ha : ∀ f g h, c (fold f g h) = c f + c g)

include h0 ha

theorem partial_fold {ι : Type*} (F : ι → Rep p N m n s)
    (hF : ∀ i j, i ≠ j → Apart (F i) (F j)) (S : Finset ι) :
    ∃ v : Rep p N m n s,
      (∀ x, v.val x = (0,-1) + ∑ i ∈ S, ((F i).val x - (0,-1))) ∧
      c v = ∑ i ∈ S, c (F i) ∧ ∀ j ∉ S, Apart (F j) v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨base p N m n s, ?_, ?_, fun j _ => apart_base (F j)⟩
    · intro x
      rw [Finset.sum_empty, add_zero]
      rfl
    · rw [Finset.sum_empty, h0]
  | @insert i S hi ih =>
    obtain ⟨v, hv, hc, hr⟩ := ih
    refine ⟨fold (F i) v (hr i hi), ?_, ?_, ?_⟩
    · intro x
      have hp : ((0,1) : E n × ℝ) = -(0,-1) := by
        apply Prod.ext <;> simp
      rw [fold_apply, hv, Finset.sum_insert hi, hp, sub_eq_add_neg ((F i).val x)]
      ac_rfl
    · rw [ha, hc, Finset.sum_insert hi]
    · intro j hj
      have hj' := mt Finset.mem_insert.mpr hj
      exact apart_fold_right (hF j i (fun e => hj' (.inl e)))
        (hr j (fun h => hj' (.inr h))) (hr i hi)

theorem fold_sum {ι : Type*} [Fintype ι] (F : ι → Rep p N m n s)
    (hF : ∀ i j, i ≠ j → Apart (F i) (F j)) (u : Rep p N m n s)
    (hu : ∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) :
    c u = ∑ i, c (F i) := by
  obtain ⟨v, hv, hc, _⟩ := partial_fold c h0 ha F hF Finset.univ
  have he : u.val = v.val := funext fun x => (hu x).trans (hv x).symm
  have huv : u = v := by
    cases u
    cases v
    congr 1
  exact (congrArg c huv).trans hc

#print axioms partial_fold
#print axioms fold_sum

end GrossCrossings.Directional.LensFoldSum44
