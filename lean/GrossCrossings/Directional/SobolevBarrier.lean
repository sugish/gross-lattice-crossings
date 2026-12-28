import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limits of direct Sobolev substitution

The chart packing and Sobolev scaling estimates in sobolev-v20.md are inputs.
Here we count the empty cells, compare the resulting exponents, and reduce
the second moment of one specified test to its centered distinct pairs.
-/

namespace GrossCrossings.Directional.SobolevBarrier

open Finset

/-- A point can occupy at most one cell. Points outside all the cells
can be assigned an arbitrary label, which only discards more cells. -/
theorem empty_cells {A I : Type*} [DecidableEq I] (points : Finset A) (cells : Finset I)
    (label : A → I) (h : 2 * points.card ≤ cells.card) :
    ∃ s : Finset I, s ⊆ cells ∧ cells.card ≤ 2 * s.card ∧
      ∀ a ∈ points, label a ∉ s := by
  refine ⟨cells \ points.image label, sdiff_subset, ?_, ?_⟩
  · have h₁ := Finset.le_card_sdiff (points.image label) cells
    have h₂ : (points.image label).card ≤ points.card := card_image_le
    omega
  · intro a ha
    exact fun hc => (mem_sdiff.mp hc).2 (mem_image_of_mem label ha)

/-- A power saving by direct substitution in the pointwise estimate,
with the common exponent capped at one. -/
theorem pointwise_bound {d α κ : ℝ} (hd : 0 ≤ d) (hc : κ ≤ 1)
    (hpack : κ ≤ d / 5) (hs : α * (d + 7 / 4) < κ) :
    α < 4 / 27 := by
  by_contra! ha
  linarith [mul_nonneg (sub_nonneg.mpr ha) hd]

/-- Without the cap, the empty-cell argument alone still excludes 2/7. -/
theorem uncapped_bound {d α κ : ℝ} (hd : 0 ≤ d)
    (hpack : κ ≤ d / 5) (hs : α * (d + 7 / 4) < κ) :
    α < 1 / 5 := by
  by_contra! ha
  linarith [mul_nonneg (sub_nonneg.mpr ha) hd]

/-- The best integer-order envelope for an estimate uniform in the test,
using one-prime and all-primes packings. -/
theorem average_bound (d : ℕ) {α γ : ℝ}
    (hone : γ ≤ 1 + 2 * (d : ℝ) / 5) (hall : γ ≤ 4 * (d : ℝ) / 5)
    (hs : α * (2 * (d : ℝ) + 7 / 2) < γ) :
    α < 22 / 95 := by
  by_contra! ha
  have h := mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α := ℝ) d)
  rcases le_or_gt d 2 with h₂ | h₂
  · have hd : (d : ℝ) ≤ 2 := by exact_mod_cast h₂
    linarith
  · have hd : 3 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h₂
    linarith

variable {I : Type*} [DecidableEq I]

/-- Ordered pairs of distinct indices, even if the two locations coincide. -/
noncomputable def cross (s : Finset I) (u : I → ℝ) : ℝ :=
  ∑ i ∈ s, u i * ∑ j ∈ s.erase i, u j

theorem split_square (s : Finset I) (u : I → ℝ) :
    (∑ i ∈ s, u i) ^ 2 = (∑ i ∈ s, u i ^ 2) + cross s u := by
  unfold cross
  rw [pow_two, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [pow_two, ← mul_add, add_sum_erase _ _ hi]

/-- A signed upper bound on the averaged centered cross term suffices.
The right side remains linear in that term, so no first moment is needed. -/
theorem square_le_cross (s : Finset I) (w f : I → ℝ) (m b : ℝ)
    (hm : 0 ≤ m ∧ m ≤ 1) (hb : 0 ≤ b)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ b) (hs : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    (∑ i ∈ s, w i * (f i - m)) ^ 2 ≤
      2 * cross s (fun i => w i * (f i - m)) + 4 * b * m + b ^ 2 := by
  let u := fun i => w i * (f i - m)
  have hd : (∑ i ∈ s, u i ^ 2) ≤ b * ((∑ i ∈ s, u i) + 2 * m) := by
    calc
      _ ≤ ∑ i ∈ s, b * (u i + w i * (2 * m)) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨wi, wb⟩ := hw i hi
        obtain ⟨fi, fu⟩ := hf i hi
        have hsq : (f i - m) ^ 2 ≤ (f i - m) + 2 * m := by
          linarith [mul_nonneg fi (sub_nonneg.mpr fu),
            mul_nonneg hm.1 (sub_nonneg.mpr hm.2), mul_nonneg fi hm.1]
        calc
          u i ^ 2 = (w i * w i) * (f i - m) ^ 2 := by unfold u; ring
          _ ≤ (b * w i) * ((f i - m) + 2 * m) :=
            mul_le_mul (mul_le_mul_of_nonneg_right wb wi) hsq (sq_nonneg _) (mul_nonneg hb wi)
          _ = _ := by unfold u; ring
      _ = _ := by rw [← mul_sum, sum_add_distrib, ← sum_mul, hs, one_mul]
  change (∑ i ∈ s, u i) ^ 2 ≤ 2 * cross s u + 4 * b * m + b ^ 2
  linarith only [split_square s u, hd, sq_nonneg ((∑ i ∈ s, u i) - b)]

end GrossCrossings.Directional.SobolevBarrier
