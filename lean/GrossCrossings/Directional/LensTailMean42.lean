import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range

/-! # A mean bound from a quadratic tail

The reciprocal bound telescopes even with natural-number division.
The first unit is counted for every entry, including zero entries.
-/

namespace GrossCrossings.Directional.LensTailMean42

open Finset

/-- The integer version of the reciprocal difference estimate at `k = j + 2`. -/
theorem step {a j M : ℕ} (h : a * (j + 2) ^ 2 ≤ M) :
    a + M / (j + 2) ≤ M / (j + 1) := by
  have ha : a * (j + 2) ≤ M / (j + 2) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [Nat.mul_assoc, ← pow_two]
    exact h
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  rw [Nat.add_mul]
  calc
    _ ≤ M / (j + 2) + M / (j + 2) * (j + 1) :=
      Nat.add_le_add ((Nat.mul_le_mul_left a (Nat.le_succ (j + 1))).trans ha) le_rfl
    _ = M / (j + 2) * (j + 2) := by rw [Nat.add_comm, ← Nat.mul_succ]
    _ ≤ M := Nat.div_mul_le_self _ _

/-- Summing the counts at all thresholds above one costs at most `M`. -/
theorem tail_sum {c : ℕ → ℕ} {M : ℕ} (h : ∀ k : ℕ, 1 < k → c k * k ^ 2 ≤ M) (N : ℕ) :
    (∑ j ∈ range N, c (j + 2)) + M / (N + 1) ≤ M := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add le_rfl (step (h (n + 2) (by omega)))).trans ih

/-- A quadratic tail above one implies a mean of at most two. -/
theorem tail_mean {f : ℕ → ℕ} {M : ℕ}
    (h : ∀ k : ℕ, 1 < k → ((range M).filter fun m => k ≤ f m).card * k ^ 2 ≤ M) :
    (∑ m ∈ range M, f m) ≤ 2 * M := by
  let N := ∑ m ∈ range M, f m
  let c := fun k => ((range M).filter fun m => k ≤ f m).card
  have bound (m : ℕ) (hm : m ∈ range M) :
      f m ≤ 1 + ∑ j ∈ range N, if j + 2 ≤ f m then 1 else 0 := by
    have hm' : f m ≤ N := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hm
    have sub : range (f m - 1) ⊆ (range N).filter (fun j => j + 2 ≤ f m) := by
      intro j hj
      simp only [mem_range, mem_filter] at hj ⊢
      omega
    have hc := card_le_card sub
    rw [card_range] at hc
    rw [← sum_filter]
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
    omega
  calc
    _ ≤ ∑ m ∈ range M, (1 + ∑ j ∈ range N, if j + 2 ≤ f m then 1 else 0) :=
      sum_le_sum bound
    _ = M + ∑ j ∈ range N, c (j + 2) := by
      rw [sum_add_distrib, sum_comm]
      simp only [c, ← sum_filter, sum_const, card_range, Nat.nsmul_eq_mul, mul_one]
    _ ≤ 2 * M := by
      rw [Nat.two_mul]
      exact Nat.add_le_add le_rfl ((Nat.le_add_right _ _).trans (tail_sum (c := c) h N))

#print axioms step
#print axioms tail_sum
#print axioms tail_mean

end GrossCrossings.Directional.LensTailMean42
