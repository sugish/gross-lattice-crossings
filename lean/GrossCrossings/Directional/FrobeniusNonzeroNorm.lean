import GrossCrossings.Directional.FrobeniusBoxNZ
import GrossCrossings.Directional.FrobeniusDyadic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dyadic normalization for the nonzero branch of the Frobenius tail

The power identity is equation (3) of `paper/directional/pairs/frobenius-tail.md`.
The remaining geometric weight is the reciprocal of 2 to the largest
dyadic exponent, with no further dependence on the other exponents.
-/

namespace GrossCrossings.Directional.FrobeniusNonzeroNorm

open FrobeniusDyadic

variable {ι : Type*} [Fintype ι] {q : ℕ} {δ Y : ℝ}

/-- Exact cancellation of the product of all dyadic side lengths. -/
theorem normalize (C : ℝ) (j : ι → ℕ) (l : ι)
    (hpow : (δ * (q : ℝ)^2)^Fintype.card ι =
      Y^Fintype.card ι * 2^(∑ i, j i)) :
    C * (10 * δ * q)^Fintype.card ι * side q j l * (∏ i, side q j i) =
      C * (10 : ℝ)^Fintype.card ι * Y^Fintype.card ι * (q : ℝ) * (1 / (2 : ℝ)^(j l)) := by
  rw [prod_side, side]
  calc
    _ = C * (10 : ℝ)^Fintype.card ι *
        ((δ * (q : ℝ)^2)^Fintype.card ι / 2^(∑ i, j i)) * q * (1 / 2^(j l)) := by
      rw [pow_two]
      simp only [mul_pow]
      ring
    _ = _ := by rw [hpow, mul_div_cancel_right₀ _ (by positivity)]

/-- Retain the factor 1/5 from the pivot count. Even the positivity of Y
is unnecessary in this form. -/
theorem card_box_fifth (j : ι → ℕ) (l : ι) (S : Finset (ι → ℕ))
    (hq : 0 < q) (hd : 0 ≤ δ) (hmin : ∀ i, j i ≤ j l)
    (hpow : (δ * (q : ℝ)^2)^Fintype.card ι =
      Y^Fintype.card ι * 2^(∑ i, j i))
    (hs : ∀ a ∈ S, (∀ i, 0 < a i ∧ (a i : ℝ) ≤ side q j i) ∧
      ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ,
        (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
        ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i) :
    (S.card : ℝ) ≤ (1/5) * (10 : ℝ)^Fintype.card ι * Y^Fintype.card ι *
      (q : ℝ) * (1 / (2 : ℝ)^(j l)) := by
  rw [← normalize (1/5) j l hpow]
  exact FrobeniusBoxNZ.card_box_fifth (side q j) l S hq hd (side_pos hq j)
    (side_min hmin) (side_le_q q j) hs

/-- The normalized count for the nonzero branch of a single box. -/
theorem card_box (j : ι → ℕ) (l : ι) (S : Finset (ι → ℕ))
    (hq : 0 < q) (hd : 0 ≤ δ) (hmin : ∀ i, j i ≤ j l)
    (hY : 0 < Y) (hpow : (δ * (q : ℝ)^2)^Fintype.card ι =
      Y^Fintype.card ι * 2^(∑ i, j i))
    (hs : ∀ a ∈ S, (∀ i, 0 < a i ∧ (a i : ℝ) ≤ side q j i) ∧
      ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ,
        (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
        ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i) :
    (S.card : ℝ) ≤ 2 * (10 : ℝ)^Fintype.card ι * Y^Fintype.card ι *
      (q : ℝ) * (1 / (2 : ℝ)^(j l)) := by
  refine (card_box_fifth j l S hq hd hmin hpow hs).trans ?_
  gcongr
  norm_num

/-- Direct interface for tuples selected using FrobeniusDyadic.InBox. -/
theorem card_in_box (j : ι → ℕ) (l : ι) (S : Finset (ι → ℕ))
    (hq : 0 < q) (hd : 0 ≤ δ) (hmin : ∀ i, j i ≤ j l)
    (hY : 0 < Y) (hpow : (δ * (q : ℝ)^2)^Fintype.card ι =
      Y^Fintype.card ι * 2^(∑ i, j i))
    (hs : ∀ a ∈ S, InBox q j a ∧
      ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ,
        (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
        ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i) :
    (S.card : ℝ) ≤ 2 * (10 : ℝ)^Fintype.card ι * Y^Fintype.card ι *
      (q : ℝ) * (1 / (2 : ℝ)^(j l)) := by
  apply card_box j l S hq hd hmin hY hpow
  intro a ha
  obtain ⟨hin, ht⟩ := hs a ha
  refine ⟨fun i => ⟨?_, (hin i).2⟩, ht⟩
  exact Nat.cast_pos.mp ((half_pos (side_pos hq j i)).trans (hin i).1)

end GrossCrossings.Directional.FrobeniusNonzeroNorm
