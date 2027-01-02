import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-! # Matching two lists while staying injective in each colour

For two subsets of equal size only the symmetric difference is moved.
Fixing any of the matched slots afterwards still gives an injective list
within each colour. Thus neither reserve entries nor a path of frames is
needed for a layer of the primary expansion.
-/

namespace GrossCrossings.Directional.LensPrimary46

variable {n : ℕ}

def Distinct (A : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  ∀ i j, (i ∈ A ↔ j ∈ A) → f i = f j → i = j

def restore (f : Fin n → Fin n) (S : Finset (Fin n)) (i : Fin n) : Fin n :=
  if i ∈ S then i else f i

theorem match_lists (A I : Finset (Fin n)) (h : A.card = I.card) :
    ∃ f : Fin n → Fin n, Function.Bijective f ∧ (∀ i, i ∈ A ↔ f i ∈ I) ∧
    ∀ S, Distinct A (restore f S) := by
  classical
  have hc : Fintype.card ↥(A \ I) = Fintype.card ↥(I \ A) := by
    simp only [Fintype.card_coe, Finset.card_sdiff, h, Finset.inter_comm I A]
  let e := Fintype.equivOfCardEq hc
  let f : Fin n → Fin n := fun i =>
    if hi : i ∈ A \ I then (e ⟨i,hi⟩).val else
    if hj : i ∈ I \ A then (e.symm ⟨i,hj⟩).val else i
  have dis (i : Fin n) (hi : i ∈ I \ A) : i ∉ A \ I :=
    fun ha => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp ha).1
  have left (x : ↥(A \ I)) : f x.val = (e x).val := by simp only [f, dif_pos x.property]
  have right (x : ↥(I \ A)) : f x.val = (e.symm x).val := by
    simp only [f, dif_neg (dis x.val x.property), dif_pos x.property]
  have fixed (i) (ha : i ∉ A \ I) (hi : i ∉ I \ A) : f i = i := by simp only [f,dif_neg ha,dif_neg hi]
  have inv : Function.Involutive f := by
    intro i
    by_cases ha : i ∈ A \ I
    · rw [show f i = _ from left ⟨i,ha⟩, right, Equiv.symm_apply_apply]
    by_cases hi : i ∈ I \ A
    · rw [show f i = _ from right ⟨i,hi⟩, left, Equiv.apply_symm_apply]
    rw [fixed i ha hi, fixed i ha hi]
  have align (i) : (i ∈ A ↔ f i ∈ I) ∧ ((i ∈ A ↔ f i ∈ A) → f i = i) := by
    by_cases ha : i ∈ A \ I
    · have hs := Finset.mem_sdiff.mp (e ⟨i,ha⟩).property
      rw [show f i = _ from left ⟨i,ha⟩]
      exact ⟨iff_of_true (Finset.mem_sdiff.mp ha).1 hs.1, fun he =>
        (hs.2 (he.mp (Finset.mem_sdiff.mp ha).1)).elim⟩
    by_cases hi : i ∈ I \ A
    · have hs := Finset.mem_sdiff.mp (e.symm ⟨i,hi⟩).property
      rw [show f i = _ from right ⟨i,hi⟩]
      exact ⟨iff_of_false (Finset.mem_sdiff.mp hi).2 hs.2, fun he =>
        ((Finset.mem_sdiff.mp hi).2 (he.mpr hs.1)).elim⟩
    rw [fixed i ha hi]
    simp only [Finset.mem_sdiff,not_and, not_not] at ha hi
    exact ⟨⟨ha,hi⟩, fun _ => rfl⟩
  refine ⟨f,inv.bijective,fun i => (align i).1,?_⟩
  intro S i j hcolor he
  unfold restore at he
  split_ifs at he with hi hj hj
  · exact he
  · exact he.trans ((align j).2 (he ▸ hcolor.symm))
  · exact ((align i).2 (he.symm ▸ hcolor)).symm.trans he
  · exact inv.injective he

theorem id_distinct (A : Finset (Fin n)) : Distinct A id := fun _ _ _ h => h

@[simp] theorem restore_empty (f : Fin n → Fin n) : restore f ∅ = f := by
  funext i
  simp [restore]

@[simp] theorem restore_univ (f : Fin n → Fin n) : restore f Finset.univ = id := by
  funext i
  simp [restore]

#print axioms match_lists

end GrossCrossings.Directional.LensPrimary46
