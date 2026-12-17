import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Selecting pairwise compatible entries from one bin

Bad pairs include the diagonal. Only an upper bound on the weight
of the bad partners of a fixed entry is needed.
-/

namespace GrossCrossings.Directional.CrossClique

open Finset

noncomputable section

variable {α : Type*} {S : Finset α} {w : α → ℝ} {δ : ℝ}
  {bad : α → α → Prop} [DecidableRel bad]

theorem extend (hw : ∀ a ∈ S, 0 ≤ w a)
    (hr : ∀ a ∈ S, bad a a) (hs : ∀ a ∈ S, ∀ b ∈ S, bad a b → bad b a)
    (hb : ∀ a ∈ S, (∑ b ∈ S, if bad a b then w b else 0) ≤ δ)
    {T : Finset α} (ht : T ⊆ S)
    (hg : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ bad a b)
    (hbig : (T.card : ℝ) * δ < ∑ a ∈ S, w a) :
    ∃ U ⊆ S, U.card = T.card + 1 ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ bad a b := by
  classical
  have hex : ∃ a ∈ S, ∀ b ∈ T, ¬ bad b a := by
    by_contra! h
    have h1 : (∑ a ∈ S, w a) ≤ ∑ a ∈ S, ∑ b ∈ T, if bad b a then w a else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨b, hbt, hba⟩ := h a ha
      have h2 := single_le_sum (f := fun c => if bad c a then w a else 0)
        (s := T) (fun c _ => by split <;> simp [hw a ha]) hbt
      simpa only [if_pos hba] using h2
    rw [sum_comm] at h1
    have h2 := h1.trans (sum_le_sum fun b hbt => hb b (ht hbt))
    rw [sum_const, nsmul_eq_mul] at h2
    exact hbig.not_ge h2
  obtain ⟨a, ha, hnew⟩ := hex
  have ha' : a ∉ T := fun h => hnew a h (hr a ha)
  refine ⟨insert a T, insert_subset ha ht, card_insert_of_notMem ha', ?_⟩
  intro b hb' c hc hne hbad
  rcases mem_insert.mp hb' with rfl | hbt
  · rcases mem_insert.mp hc with rfl | hct
    · exact hne rfl
    · exact hnew c hct (hs _ ha _ (ht hct) hbad)
  · rcases mem_insert.mp hc with rfl | hct
    · exact hnew b hbt hbad
    · exact hg b hbt c hct hne hbad

theorem greedy (hw : ∀ a ∈ S, 0 ≤ w a)
    (hr : ∀ a ∈ S, bad a a) (hs : ∀ a ∈ S, ∀ b ∈ S, bad a b → bad b a)
    (hb : ∀ a ∈ S, (∑ b ∈ S, if bad a b then w b else 0) ≤ δ)
    (hd : 0 ≤ δ) (k : ℕ) (hbig : (k : ℝ) * δ < ∑ a ∈ S, w a) :
    ∃ T ⊆ S, T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ bad a b := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hbig
    have hk : (k : ℝ) * δ < ∑ a ∈ S, w a := by linarith
    obtain ⟨T, ht, he, hg⟩ := ih hk
    have h := extend hw hr hs hb ht hg (by rwa [he])
    rwa [he] at h

theorem greedy_succ (hw : ∀ a ∈ S, 0 ≤ w a)
    (hr : ∀ a ∈ S, bad a a) (hs : ∀ a ∈ S, ∀ b ∈ S, bad a b → bad b a)
    (hb : ∀ a ∈ S, (∑ b ∈ S, if bad a b then w b else 0) ≤ δ)
    (hd : 0 ≤ δ) (k : ℕ) (hbig : (k : ℝ) * δ < ∑ a ∈ S, w a) :
    ∃ T ⊆ S, T.card = k + 1 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ bad a b := by
  obtain ⟨T, ht, he, hg⟩ := greedy hw hr hs hb hd k hbig
  have h := extend hw hr hs hb ht hg (by rwa [he])
  rwa [he] at h

/-- A local recurrence on all subsets of a fixed set of bins.
The first bound in the conclusion is strict even for the empty set.
For a nonempty set the same half-factor works for every deletion. -/
theorem local_positive {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (Z : Finset ι → ℝ) (p : ι → ι → ℝ)
    (hz : Z ∅ = 1) (hp : ∀ i ∈ U, ∀ j ∈ U, 0 ≤ p i j)
    (hrow : ∀ S ⊆ U, ∀ i ∈ S, (∑ j ∈ S.erase i, p i j) ≤ 1 / 16)
    (hrec : ∀ S ⊆ U, ∀ i ∈ S,
      Z (S.erase i) - (∑ j ∈ S.erase i, p i j * Z ((S.erase i).erase j)) ≤ Z S) :
    ∀ S ⊆ U, 0 < Z S ∧ ∀ i ∈ S, (1 / 2) * Z (S.erase i) ≤ Z S := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hu
    have h (i : ι) (hi : i ∈ S) :
        0 < Z (S.erase i) ∧ (1 / 2) * Z (S.erase i) ≤ Z S := by
      have hsub : S.erase i ⊆ U := (erase_subset i S).trans hu
      obtain ⟨hpos, hratio⟩ := ih (S.erase i) (erase_ssubset hi) hsub
      have hcost : (∑ j ∈ S.erase i, p i j * Z ((S.erase i).erase j)) ≤
          (1 / 16) * (2 * Z (S.erase i)) := by
        apply le_trans _ (mul_le_mul_of_nonneg_right (hrow S hu i hi)
          (by linarith only [hpos] : 0 ≤ 2 * Z (S.erase i)))
        rw [sum_mul]
        refine sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (by linarith only [hratio j hj])
          (hp i (hu hi) j (hsub hj))
      exact ⟨hpos, by linarith only [hpos, hcost, hrec S hu i hi]⟩
    refine ⟨?_, fun i hi => (h i hi).2⟩
    rcases S.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [he, hz]
      exact zero_lt_one
    · obtain ⟨hpos, hratio⟩ := h i hi
      linarith

end
end GrossCrossings.Directional.CrossClique
