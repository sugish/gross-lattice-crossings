import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A box lower bound for a linear congruence

Group the nonnegative rectangle by residues of b*j - x. Translation by
a chosen member embeds each nonempty fibre into the same symmetric box.
No coprimality condition on j and D is needed.
-/

namespace GrossCrossings.Directional.GapBox
open Finset

abbrev Point := ℤ × ℤ

def solutions (B X D j : ℕ) : Finset Point :=
  (Icc (-(B:ℤ)) B ×ˢ Icc (-(X:ℤ)) X).filter
    (fun p => p.1 * j ≡ p.2 [ZMOD (D:ℤ)])

theorem mem_solutions {B X D j : ℕ} {p : Point} :
    p ∈ solutions B X D j ↔ |p.1| ≤ B ∧ |p.2| ≤ X ∧ p.1*j ≡ p.2 [ZMOD (D:ℤ)] := by
  simp only [solutions,mem_filter,mem_product,mem_Icc,abs_le,and_assoc]

def residue (D j : ℕ) (p : Point) : ℤ := (p.1*j-p.2) % D

theorem difference {B X D j : ℕ} {p q : Point}
    (hp : p ∈ Icc (0:ℤ) B ×ˢ Icc (0:ℤ) X)
    (hq : q ∈ Icc (0:ℤ) B ×ˢ Icc (0:ℤ) X)
    (he : residue D j p = residue D j q) :
    p-q ∈ solutions B X D j := by
  have hm : p.1*j-p.2 ≡ q.1*j-q.2 [ZMOD (D:ℤ)] := he
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp hm
  simp only [mem_product,mem_Icc] at hp hq
  rw [mem_solutions,Prod.fst_sub,Prod.snd_sub,abs_le,abs_le]
  refine ⟨by omega,by omega,Int.modEq_iff_dvd.mpr ⟨s,?_⟩⟩
  linarith only [hs]

/-- Each fibre translates injectively, including when D has common factors
with the slope. -/
theorem fibre_bound {B X D j : ℕ} (S : Finset Point)
    (hS : S ⊆ Icc (0:ℤ) B ×ˢ Icc (0:ℤ) X)
    (hr : ∀ p ∈ S, ∀ q ∈ S, residue D j p = residue D j q) :
    S.card ≤ (solutions B X D j).card := by
  rcases S.eq_empty_or_nonempty with h | ⟨q,hq⟩
  · simp [h]
  apply card_le_card_of_injOn (fun p => p-q)
  · intro p hp
    exact difference (hS hp) (hS hq) (hr p hp q hq)
  · intro p _ r _ he
    exact sub_left_injective he

/-- Pigeonhole bound for any subset of the nonnegative rectangle. -/
theorem subset_bound {B X D : ℕ} (j : ℕ) (hD : 0 < D) (S : Finset Point)
    (hS : S ⊆ Icc (0:ℤ) B ×ˢ Icc (0:ℤ) X) :
    S.card ≤ (solutions B X D j).card * D := by
  let F (r : ℤ) := S.filter (fun p => residue D j p = r)
  calc
    _ ≤ ((Ico (0:ℤ) D).biUnion F).card := by
      apply card_le_card
      intro p hp
      refine mem_biUnion.mpr ⟨residue D j p,mem_Ico.mpr ?_,mem_filter.mpr ⟨hp,rfl⟩⟩
      exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    _ ≤ ∑ r ∈ Ico (0:ℤ) D, (F r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ Ico (0:ℤ) D, (solutions B X D j).card := by
      apply sum_le_sum
      intro r _
      apply fibre_bound (F r) ((filter_subset _ _).trans hS)
      intro p hp q hq
      exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,Int.card_Ico]
      simp [mul_comm]

/-- The compression lower bound, also valid when B or X is zero. -/
theorem card_solutions (B X D j : ℕ) (hD : 0 < D) :
    (B+1)*(X+1) ≤ (solutions B X D j).card * D := by
  have h := subset_bound (B := B) (X := X) j hD _ (Subset.refl _)
  rw [card_product,Int.card_Icc,Int.card_Icc] at h
  simpa using h

end GrossCrossings.Directional.GapBox
