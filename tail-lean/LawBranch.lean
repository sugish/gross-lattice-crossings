import LawCut
import LawCount
import LawFactor

/-!
# Exact weight of the two surviving sign patterns

The unit class and five positive signs are fixed. The sign at 7 is
free, but determines how many further signs must be negative.
Only the coordinates tested in the two branches need to belong to Q.
-/

namespace LowerLaw
open GrossCrossings.Directional.Tail

def fixed : Finset ℕ := {5,7,11,31,59,79}

def survive (x : ℝ) (a : (ZMod 24)ˣ) (e : ℕ → Bool) : Prop :=
  a = 1 ∧ (∀ q ∈ fixed, q ≠ 7 → e q = true) ∧
    ¬ ∃ q, small x (fun r => e r = true) q

theorem small_iff_cut {x : ℝ} (hx : 20 < x) (e : ℕ → Bool) (q : ℕ) :
    small x (fun r => e r = true) q ↔ q ∈ cut x (e 7) ∧ e q = true := by
  rw [mem_cut hx, small]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

private def prescribed (b : Bool) (q : ℕ) : Bool :=
  if q = 7 then b else decide (q ∈ fixed)

private def branch (x : ℝ) (b : Bool) (a : (ZMod 24)ˣ) (e : ℕ → Bool) : Prop :=
  a = 1 ∧ ∀ q ∈ fixed ∪ cut x b, e q = prescribed b q

private theorem branch_iff {x : ℝ} (hx : 20 < x) (b : Bool)
    (a : (ZMod 24)ˣ) (e : ℕ → Bool) :
    branch x b a e ↔ survive x a e ∧ e 7 = b := by
  have h7 : 7 ∈ fixed := by decide
  have hd : Disjoint fixed (cut x b) := cut_disjoint x b hx
  constructor
  · rintro ⟨ha,h⟩
    have hb : e 7 = b := by
      simpa [prescribed] using h 7 (Finset.mem_union_left _ h7)
    refine ⟨⟨ha, ?_, ?_⟩, hb⟩
    · intro q hq hn
      simpa [prescribed, hn, hq] using h q (Finset.mem_union_left _ hq)
    · rintro ⟨q, hq⟩
      obtain ⟨hc,hpos⟩ := (small_iff_cut hx e q).mp hq
      rw [hb] at hc
      have hn : q ∉ fixed := fun hf => Finset.disjoint_left.mp hd hf hc
      have hne : q ≠ 7 := fun he => hn (he.symm ▸ h7)
      have hneg : e q = false := by
        simpa [prescribed, hne, hn] using h q (Finset.mem_union_right _ hc)
      exact Bool.false_ne_true (hneg.symm.trans hpos)
  · rintro ⟨⟨ha,hf,hs⟩,hb⟩
    refine ⟨ha,?_⟩
    intro q hq
    by_cases hne : q = 7
    · subst q
      simpa [prescribed] using hb
    by_cases hm : q ∈ fixed
    · simpa [prescribed, hne, hm] using hf q hm hne
    have hc : q ∈ cut x (e 7) := by
      rw [hb]
      exact (Finset.mem_union.mp hq).resolve_left hm
    have hneg : e q ≠ true := fun he => hs ⟨q, (small_iff_cut hx e q).mpr ⟨hc,he⟩⟩
    simpa [prescribed, hne, hm] using hneg

private theorem sample_branch (x : ℝ) (hx : 20 < x) (Q : Finset ℕ)
    (hfix : fixed ⊆ Q) (b : Bool) (hc : cut x b ⊆ Q) :
    sample Q (branch x b) = weight (if b then N' x else N x) := by
  have h : fixed ∪ cut x b ⊆ Q := Finset.union_subset hfix hc
  have hd : Disjoint fixed (cut x b) := cut_disjoint x b hx
  have hf : fixed.card = 6 := by decide
  unfold branch
  rw [cylinder h (prescribed b), Finset.card_union_of_disjoint hd, hf, card_cut x b hx,
    ← Nat.add_assoc, weight]

theorem sample_survive (x : ℝ) (hx : 20 < x) (Q : Finset ℕ) (hfix : fixed ⊆ Q)
    (hcut : ∀ b, cut x b ⊆ Q) :
    sample Q (survive x) = GrossCrossings.Directional.Tail.mass x := by
  have h : ∀ a e, survive x a e ↔ branch x false a e ∨ branch x true a e := by
    intro a e
    rw [branch_iff hx, branch_iff hx]
    cases e 7 <;> simp
  have hd : ∀ a e, ¬ (branch x false a e ∧ branch x true a e) := by
    rintro a e ⟨hl,hr⟩
    exact Bool.false_ne_true (((branch_iff hx _ a e).mp hl).2.symm.trans
      ((branch_iff hx _ a e).mp hr).2)
  rw [sample_congr Q h, sample_union Q _ _ hd,
      sample_branch x hx Q hfix false (hcut false),
      sample_branch x hx Q hfix true (hcut true)]
  rfl

end LowerLaw

#print axioms LowerLaw.small_iff_cut
#print axioms LowerLaw.sample_survive
