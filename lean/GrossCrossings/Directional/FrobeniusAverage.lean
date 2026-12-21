import GrossCrossings.Directional.FrobeniusTailLower

/-!
# The fixed-modulus gcd average

A residue contributes at most a constant unless its gcd with the modulus
lies in a common multiplicative band. A single threshold in the weak
tail controls all the exceptional residues at once.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusTailLower

namespace GrossCrossings.Directional.FrobeniusAverage

variable {q n : ℕ} {Y A B : ℝ}

/-- Extend the weak-tail comparison to every real cutoff, including negative cutoffs. -/
theorem cutoff_le (m : ℕ) (hq : 0 < q) (u : ℝ) :
    (max 1 u) ^ m * gcdTail q u ≤ max 1 (gcdWeak m q) := by
  rcases le_total 1 u with h | h
  · rw [max_eq_right h]
    exact (le_gcdWeak m hq h).trans (le_max_right _ _)
  · rw [max_eq_left h, one_pow, one_mul]
    exact (gcdTail_le_one hq u).trans (le_max_left _ _)

private lemma band {g : ℕ} (hg : 0 < g) (hY : 0 < Y)
    (hlo : Y ≤ (g : ℝ) ^ 2) (hhi : (g : ℝ) ≤ Y ^ n) :
    Real.log Y / 2 ≤ Real.log g ∧
    1 + Real.log g ≤ (1 + 2 * (n : ℝ)) * max 1 (Real.log Y / 2) := by
  constructor
  · have hh := Real.log_le_log hY hlo
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  · have hh := Real.log_le_log (by positivity : 0 < (g : ℝ)) hhi
    rw [Real.log_pow] at hh
    have h := le_max_right (1 : ℝ) (Real.log Y / 2)
    linarith [le_max_left (1 : ℝ) (Real.log Y / 2),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

private lemma sum_indicator (hq : 0 < q) (m : ℕ) (u D : ℝ) :
    (∑ t ∈ range q,
      (A + if u ≤ Real.log (Nat.gcd q t) then D * (max 1 u) ^ m else 0)) =
      (q : ℝ) * (A + D * ((max 1 u) ^ m * gcdTail q u)) := by
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul, gcdTail]
  field_simp

/-- A sharper form in which the logarithmic exponent can be chosen independently
of the exponent defining the band. -/
theorem sum_le_max (m : ℕ) (hq : 0 < q) (hY : 0 < Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (W : ℕ → ℝ) (hW : ∀ t < q, W t ≤ A ∨
      ((Nat.gcd q t : ℝ) ≤ Y ^ n ∧ Y ≤ (Nat.gcd q t : ℝ) ^ 2 ∧
        W t ≤ B * (1 + Real.log (Nat.gcd q t)) ^ m)) :
    ∑ t ∈ range q, W t ≤
      (q : ℝ) * (A + B * (1 + 2 * (n : ℝ)) ^ m * max 1 (gcdWeak m q)) := by
  let D := B * (1 + 2 * (n : ℝ)) ^ m
  let u := Real.log Y / 2
  have hD : 0 ≤ D := by unfold D; positivity
  have hu : 0 ≤ max 1 u := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ ∑ t ∈ range q,
        (A + if u ≤ Real.log (Nat.gcd q t) then D * (max 1 u) ^ m else 0) := by
      apply sum_le_sum
      intro t ht
      rcases hW t (mem_range.mp ht) with h | ⟨hhi, hlo, h⟩
      · apply h.trans
        apply le_add_of_nonneg_right
        split <;> positivity
      · have hg := Nat.gcd_pos_of_pos_left t hq
        obtain ⟨hu', hlog⟩ := band hg hY hlo hhi
        rw [if_pos hu']
        refine h.trans (le_trans ?_ (le_add_of_nonneg_left hA))
        have hg₁ : (1 : ℝ) ≤ Nat.gcd q t := by exact_mod_cast hg
        have h₀ : 0 ≤ 1 + Real.log (Nat.gcd q t) :=
          add_nonneg zero_le_one (Real.log_nonneg hg₁)
        have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hlog m) hB
        rw [mul_pow, ← mul_assoc] at hp
        exact hp
    _ = (q : ℝ) * (A + D * ((max 1 u) ^ m * gcdTail q u)) :=
      sum_indicator hq m u D
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (cutoff_le m hq u) hD) A) (by positivity)

/-- Fixed-modulus average for the logarithmic exponent n − 2. -/
theorem sum_le (_hn : 2 ≤ n) (hY : 0 < Y) (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (W : ℕ → ℝ) (hW : ∀ t < q, W t ≤ A ∨
      ((Nat.gcd q t : ℝ) ≤ Y ^ n ∧ Y ≤ (Nat.gcd q t : ℝ) ^ 2 ∧
        W t ≤ B * (1 + Real.log (Nat.gcd q t)) ^ (n - 2))) :
    ∑ t ∈ range q, W t ≤ (q : ℝ) * (A + B * (1 + 2 * (n : ℝ)) ^ (n - 2)) *
      (1 + gcdWeak (n - 2) q) := by
  have hw := gcdWeak_nonneg (n - 2) hq
  have hmax : max 1 (gcdWeak (n - 2) q) ≤ 1 + gcdWeak (n - 2) q :=
    max_le (le_add_of_nonneg_right hw) (le_add_of_nonneg_left zero_le_one)
  refine (sum_le_max (n - 2) hq hY hA hB W hW).trans ?_
  rw [mul_assoc (q : ℝ), add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (le_mul_of_one_le_right hA (le_add_of_nonneg_right hw))
    (mul_le_mul_of_nonneg_left hmax (by positivity))

end GrossCrossings.Directional.FrobeniusAverage
