import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-! # Threshold weights on finite coordinate sets

Replacing all entries of a nonempty set by zero before taking the maximum
includes zero even when the complement is empty. The weights depend
continuously on the coordinates for each fixed set.
-/

noncomputable section
namespace GrossCrossings.Directional.LensThreshold37

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Positive support, the ordinary support for nonnegative coordinates. -/
def support (x : I → ℝ) : Finset I := univ.filter fun i => 0 < x i

@[simp] theorem mem_support {x : I → ℝ} {i : I} : i ∈ support x ↔ 0 < x i := by
  simp [support]

theorem mem_support_iff_ne_zero {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (i : I) :
    i ∈ support x ↔ x i ≠ 0 :=
  mem_support.trans ((hx i).lt_iff_ne.trans ne_comm)

theorem support_sum (x : I → ℝ) (y : J → ℝ) :
    support (Sum.elim x y) = (support x).disjSum (support y) := by
  ext i
  cases i <;> simp

theorem card_support_sum (x : I → ℝ) (y : J → ℝ) :
    (support (Sum.elim x y)).card = (support x).card + (support y).card := by
  rw [support_sum, card_disjSum]

variable [DecidableEq I] [DecidableEq J]

def weight (A : Finset I) (x : I → ℝ) : ℝ :=
  if h : A.Nonempty then
    max 0 (A.inf' h x - univ.sup' (h.mono (subset_univ A))
      (fun i => if i ∈ A then 0 else x i))
  else 0

theorem weight_nonneg (A : Finset I) (x : I → ℝ) : 0 ≤ weight A x := by
  unfold weight
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem continuous_weight (A : Finset I) : Continuous (weight A) := by
  unfold weight
  by_cases h : A.Nonempty
  · simp only [dif_pos h]
    refine continuous_const.max (Continuous.sub ?_ ?_)
    · exact Continuous.finset_inf'_apply (f := fun i (x : I → ℝ) => x i) h
        (fun i _ => continuous_apply i)
    · apply Continuous.finset_sup'_apply
        (f := fun i (x : I → ℝ) => if i ∈ A then 0 else x i)
      intro i _
      by_cases hi : i ∈ A
      · simp only [if_pos hi]
        exact continuous_const
      · simp only [if_neg hi]
        exact continuous_apply i
  · simp only [dif_neg h]
    exact continuous_const

theorem weight_pos_iff {A : Finset I} {x : I → ℝ} :
    0 < weight A x ↔ A.Nonempty ∧ (∀ i ∈ A, 0 < x i) ∧
      ∀ i ∈ A, ∀ j ∉ A, x j < x i := by
  by_cases h : A.Nonempty
  · rw [weight, dif_pos h, lt_max_iff, lt_self_iff_false, false_or, sub_pos, lt_inf'_iff]
    simp only [sup'_lt_iff, mem_univ, forall_const]
    constructor
    · intro ht
      refine ⟨h, fun i hi => ?_, fun i hi j hj => ?_⟩
      · simpa only [if_pos hi] using ht i hi i
      · simpa only [if_neg hj] using ht i hi j
    · rintro ⟨_, hp, hlt⟩ i hi j
      by_cases hj : j ∈ A
      · simpa only [if_pos hj] using hp i hi
      · simpa only [if_neg hj] using hlt i hi j hj
  · simp [weight, h]

theorem support_pos (x : I → ℝ) (hne : (support x).Nonempty) :
    0 < weight (support x) x := by
  refine weight_pos_iff.mpr ⟨hne, fun _ h => mem_support.mp h, ?_⟩
  intro i hi j hj
  exact (le_of_not_gt (mt mem_support.mpr hj)).trans_lt (mem_support.mp hi)

theorem positive_subset {A : Finset I} {x : I → ℝ} (h : 0 < weight A x) :
    A ⊆ support x :=
  fun i hi => mem_support.mpr ((weight_pos_iff.mp h).2.1 i hi)

theorem positive_chain {A B : Finset I} {x : I → ℝ}
    (hA : 0 < weight A x) (hB : 0 < weight B x) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact .inl h
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
  right
  intro j hj
  by_contra hj'
  exact (weight_pos_iff.mp hA).2.2 i hi j hj' |>.not_ge
    ((weight_pos_iff.mp hB).2.2 j hj i hi').le

theorem positive_eq_of_card_eq {A B : Finset I} {x : I → ℝ}
    (hA : 0 < weight A x) (hB : 0 < weight B x) (hc : A.card = B.card) : A = B := by
  rcases positive_chain hA hB with h | h
  · exact eq_of_subset_of_card_le h hc.ge
  · exact (eq_of_subset_of_card_le h hc.le).symm

theorem weight_equiv (e : I ≃ J) (A : Finset I) (x : I → ℝ) :
    weight (A.map e.toEmbedding) (x ∘ e.symm) = weight A x := by
  by_cases h : A.Nonempty
  · have he : (A.map e.toEmbedding).Nonempty := map_nonempty.mpr h
    rw [weight, dif_pos he, weight, dif_pos h, inf'_map]
    have hin : (x ∘ e.symm) ∘ e.toEmbedding = x := by
      funext i
      simp
    have hterm (i : I) :
        (if e i ∈ A.map e.toEmbedding then 0 else (x ∘ e.symm) (e i)) =
          (if i ∈ A then 0 else x i) := by simp
    rw [hin]
    congr 2
    apply le_antisymm
    · apply sup'_le
      intro j _
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hterm]
      exact le_sup' (fun r => if r ∈ A then 0 else x r) (mem_univ i)
    · apply sup'_le
      intro i _
      rw [← hterm i]
      exact le_sup' (fun r => if r ∈ A.map e.toEmbedding then 0 else (x ∘ e.symm) r)
        (mem_univ (e i))
  · simp [weight, map_nonempty, h]

omit [DecidableEq I] [DecidableEq J] in
theorem support_equiv (e : I ≃ J) (x : I → ℝ) :
    support (x ∘ e.symm) = (support x).map e.toEmbedding := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp

theorem continuous_weight_sum (A : Finset (I ⊕ J)) :
    Continuous (fun z : (I → ℝ) × (J → ℝ) => weight A (Sum.elim z.1 z.2)) := by
  apply (continuous_weight A).comp
    (f := fun z : (I → ℝ) × (J → ℝ) => Sum.elim z.1 z.2)
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

#print axioms support_pos
#print axioms positive_chain
#print axioms continuous_weight
#print axioms weight_equiv

end GrossCrossings.Directional.LensThreshold37
