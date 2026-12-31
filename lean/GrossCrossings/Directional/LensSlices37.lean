import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range

/-!
# Counting pieces of an ordered simplex

A positive overlap between a vertex interval and a slice gives one occupied
pair. Number the vertices and slices separately. Their rank sum is injective
on the occupied pairs. A map from slices to outputs can merge the two outer
pieces in an adjacent exchange. Empty slices are allowed, and each final
output is required to be nonempty for the dimension estimate.
-/

namespace GrossCrossings.Directional.LensSlices37

variable {I J O : Type*}

section Ordered

variable [LinearOrder I] [LinearOrder J]

/-- The occupied positions increase weakly in slice order as the vertex increases. -/
def Noncrossing (s : Finset (I × J)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.1 < b.1 → a.2 ≤ b.2

/-- Ordered intervals give a noncrossing relation on their positive overlaps. -/
theorem noncrossing_of_intervals {R : Type*} [LinearOrder R]
    (l r : I → R) (L U : J → R) (s : Finset (I × J))
    (hv : ∀ i i', i < i' → r i ≤ l i') (hj : ∀ j j', j < j' → U j ≤ L j')
    (hs : ∀ a ∈ s, l a.1 < U a.2 ∧ L a.2 < r a.1) :
    Noncrossing s := by
  intro a ha b hb hab
  apply le_of_not_gt
  intro hba
  have h := lt_of_lt_of_le (hs b hb).1 (hj _ _ hba)
  exact (not_lt_of_ge (hv _ _ hab)) (h.trans (hs a ha).2)

private def pos (v : Finset I) (x : I) : ℕ := (v.filter (· < x)).card

private theorem pos_lt {v : Finset I} {x : I} (hx : x ∈ v) : pos v x < v.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  exact lt_irrefl x (Finset.mem_filter.mp (h hx)).2

private theorem pos_strict {v : Finset I} {x y : I} (hx : x ∈ v) (h : x < y) :
    pos v x < pos v y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hzv, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzv, hzx.trans h⟩
  · intro sub
    exact lt_irrefl x (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hx, h⟩))).2

private theorem pos_mono {v : Finset I} {x y : I} (hx : x ∈ v) (h : x ≤ y) :
    pos v x ≤ pos v y := by
  rcases h.eq_or_lt with he | hl
  · rw [he]
  · exact (pos_strict hx hl).le

/-- If there are h vertices and j slices, there are at most h + j - 1 occupied
pairs. The bound also holds when either indexing set is empty. -/
theorem card_occupied {v : Finset I} {u : Finset J} {s : Finset (I × J)}
    (hin : ∀ a ∈ s, a.1 ∈ v ∧ a.2 ∈ u) (h : Noncrossing s) :
    s.card ≤ v.card + u.card - 1 := by
  let f : I × J → ℕ := fun a => pos v a.1 + pos u a.2
  have step : ∀ a ∈ s, ∀ b ∈ s, a.1 < b.1 → f a < f b := by
    intro a ha b hb hab
    exact Nat.add_lt_add_of_lt_of_le (pos_strict (hin a ha).1 hab)
      (pos_mono (hin a ha).2 (h a ha b hb hab))
  suffices s.card ≤ (Finset.range (v.card + u.card - 1)).card by simpa using this
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    apply Finset.mem_range.mpr
    have hv := pos_lt (hin a ha).1
    have hu := pos_lt (hin a ha).2
    unfold f
    omega
  · intro a ha b hb he
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact (ne_of_lt (step a ha b hb hlt) he).elim
    · apply Prod.ext heq
      have he' : pos u a.2 = pos u b.2 := by
        unfold f at he
        rw [heq] at he
        exact Nat.add_left_cancel he
      rcases lt_trichotomy a.2 b.2 with hlt' | heq' | hgt'
      · exact (ne_of_lt (pos_strict (hin a ha).2 hlt') he').elim
      · exact heq'
      · exact (ne_of_lt (pos_strict (hin b hb).2 hgt') he'.symm).elim
    · exact (ne_of_lt (step b hb a ha hgt) he.symm).elim

theorem card_le_vertices_add_cuts {v : Finset I} {u : Finset J} {s : Finset (I × J)}
    (hin : ∀ a ∈ s, a.1 ∈ v ∧ a.2 ∈ u) (h : Noncrossing s) :
    s.card ≤ v.card + (u.card - 1) := by
  have hle := card_occupied hin h
  omega

end Ordered

section Outputs

variable [DecidableEq I] [DecidableEq O]

/-- A vertex counted twice in two slices with the same output is retained once. -/
def outputSupport (s : Finset (I × J)) (g : J → O) (o : O) : Finset I :=
  (s.filter (fun a => g a.2 = o)).image Prod.fst

def totalDim (s : Finset (I × J)) (g : J → O) (out : Finset O) : ℕ :=
  ∑ o ∈ out, ((outputSupport s g o).card - 1)

theorem support_card_sum (s : Finset (I × J)) (g : J → O) (out : Finset O) :
    (∑ o ∈ out, (outputSupport s g o).card) ≤ s.card := by
  calc
    _ ≤ ∑ o ∈ out, (s.filter (fun a => g a.2 = o)).card := by
      exact Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = (s.filter (fun a => g a.2 ∈ out)).card :=
      Finset.sum_card_fiberwise_eq_card_filter s out (fun a => g a.2)
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset _ _)

theorem dim_add_outputs_le {s : Finset (I × J)} {g : J → O} {out : Finset O}
    (hc : ∀ o ∈ out, (outputSupport s g o).Nonempty) :
    totalDim s g out + out.card ≤ s.card := by
  have he : (∑ o ∈ out, (outputSupport s g o).card) =
      ∑ o ∈ out, ((outputSupport s g o).card - 1 + 1) := by
    refine Finset.sum_congr rfl ?_
    intro o ho
    exact (Nat.sub_add_cancel (Finset.card_pos.mpr (hc o ho))).symm
  have h := support_card_sum s g out
  rw [he, Finset.sum_add_distrib] at h
  simpa [totalDim] using h

end Outputs

section Bounds

variable [LinearOrder I] [LinearOrder J] [DecidableEq O]
variable {v : Finset I} {u : Finset J} {s : Finset (I × J)} {g : J → O} {out : Finset O}

/-- Extra pieces measure the excess of the number of ordered slices over the
number of final outputs. The output assignment itself need not be monotone. -/
theorem dim_le_of_extra {extra : ℕ}
    (hin : ∀ a ∈ s, a.1 ∈ v ∧ a.2 ∈ u) (h : Noncrossing s)
    (hc : ∀ o ∈ out, (outputSupport s g o).Nonempty)
    (hu : u.card ≤ out.card + extra) :
    totalDim s g out ≤ (v.card - 1) + extra := by
  have h1 := card_occupied hin h
  have h2 := dim_add_outputs_le hc
  omega

/-- With t output intervals the sum of the face dimensions is at most h - 1. -/
theorem ordinary_dim_le
    (hin : ∀ a ∈ s, a.1 ∈ v ∧ a.2 ∈ u) (h : Noncrossing s)
    (hc : ∀ o ∈ out, (outputSupport s g o).Nonempty)
    (hu : u.card = out.card) :
    totalDim s g out ≤ v.card - 1 :=
  dim_le_of_extra (extra := 0) hin h hc hu.le

/-- With at most t + 1 ordered slices assigned to t final outputs, including
the two disjoint outer slices of an adjacent exchange, the cost is at most one. -/
theorem exchange_dim_le
    (hin : ∀ a ∈ s, a.1 ∈ v ∧ a.2 ∈ u) (h : Noncrossing s)
    (hc : ∀ o ∈ out, (outputSupport s g o).Nonempty)
    (hu : u.card ≤ out.card + 1) :
    totalDim s g out ≤ (v.card - 1) + 1 :=
  dim_le_of_extra hin h hc hu

end Bounds

end GrossCrossings.Directional.LensSlices37
