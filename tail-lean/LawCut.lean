import Mathlib
import GrossCrossings.Directional.TailJumps

/-!
# The finite set of excluded primes in each branch

All four cutoffs are strict. A positive sign at 7 replaces the
cutoff on the class 17 by the larger cutoff. The two intervals
overlap, so they contribute a single row to the cardinality.
-/

noncomputable section
namespace LowerLaw
open GrossCrossings.Directional.Tail

private def ap (r : ℕ) (y : ℝ) : Finset ℕ :=
  (Finset.range ⌈y⌉₊).filter fun q => q.Prime ∧ q % 24 = r

private theorem mem_ap {q r : ℕ} {y : ℝ} :
    q ∈ ap r y ↔ q.Prime ∧ q % 24 = r ∧ (q : ℝ) < y := by
  rw [ap, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

private theorem ap_card (r : ℕ) (y : ℝ) : (ap r y).card = piLT r y := by
  have h : {q : ℕ | q.Prime ∧ q % 24 = r ∧ (q : ℝ) < y} = (ap r y : Set ℕ) := by
    ext q
    exact mem_ap.symm
  rw [piLT, h, Set.ncard_coe_finset]

private theorem ap_disjoint {r s : ℕ} (h : r ≠ s) {y z : ℝ} :
    Disjoint (ap r y) (ap s z) := by
  refine Finset.disjoint_left.mpr fun _ h₁ h₂ => h ?_
  exact (mem_ap.mp h₁).2.1.symm.trans (mem_ap.mp h₂).2.1

/-- The branch parameter is true exactly when the sign at 7 is positive. -/
def cut (x : ℝ) (b : Bool) : Finset ℕ :=
  ap 13 (3*x) ∪ ap 17 (if b then 25*x/7 else x) ∪ ap 19 (5*x) ∪ ap 23 (25*x)

theorem mem_cut {x : ℝ} {b : Bool} {q : ℕ} (hx : 20 < x) :
    q ∈ cut x b ↔ q.Prime ∧
      ((q % 24 = 13 ∧ (q : ℝ) < 3*x) ∨
       (q % 24 = 17 ∧ ((q : ℝ) < x ∨ (b = true ∧ (q : ℝ) < 25*x/7))) ∨
       (q % 24 = 19 ∧ (q : ℝ) < 5*x) ∨ (q % 24 = 23 ∧ (q : ℝ) < 25*x)) := by
  have h : (q : ℝ) < x → (q : ℝ) < 25*x/7 := by intro hq; linarith
  cases b <;> simp only [cut, Finset.mem_union, mem_ap, Bool.false_eq_true, ite_true, ite_false] <;>
    tauto

theorem card_cut (x : ℝ) (b : Bool) (hx : 20 < x) :
    (cut x b).card = if b then N' x else N x := by
  have h : ∀ y : ℝ,
      (ap 13 (3*x) ∪ ap 17 y ∪ ap 19 (5*x) ∪ ap 23 (25*x)).card =
        piLT 13 (3*x) + piLT 17 y + piLT 19 (5*x) + piLT 23 (25*x) := by
    intro y
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint]
    · simp only [ap_card]
    all_goals
      repeat' first
        | exact ap_disjoint (by decide)
        | apply Finset.disjoint_union_left.mpr; constructor
  obtain ⟨h13,h17,h19,h23,h7⟩ := counts x
  rw [cut, h]
  cases b <;> simp [N, N', h13, h17, h19, h23, h7]

theorem cut_ge {x : ℝ} {b : Bool} {q : ℕ} (hx : 20 < x) (h : q ∈ cut x b) :
    5 ≤ q ∧ (q : ℝ) < 36*x := by
  rcases (mem_cut hx).mp h with ⟨_, ⟨hr,hq⟩ | ⟨hr,hq | ⟨_,hq⟩⟩ | ⟨hr,hq⟩ | ⟨hr,hq⟩⟩ <;>
    exact ⟨by omega, by linarith⟩

theorem cut_disjoint (x : ℝ) (b : Bool) (hx : 20 < x) :
    Disjoint ({5,7,11,31,59,79} : Finset ℕ) (cut x b) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rw [mem_cut hx] at hc
  omega

end LowerLaw
end

#print axioms LowerLaw.mem_cut
#print axioms LowerLaw.card_cut
#print axioms LowerLaw.cut_ge
#print axioms LowerLaw.cut_disjoint
