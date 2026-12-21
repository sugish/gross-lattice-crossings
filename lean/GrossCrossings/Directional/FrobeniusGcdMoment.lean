import GrossCrossings.Directional.FrobeniusTailLower

/-!
# Logarithmic moments of the gcd at a fixed modulus

A residue with log gcd in [i,i+1), i ≥ 1, contributes at most
(3i)^r. The weak tail of order r+2 pays for that band with a loss
of i⁻². The finite sum of these losses is at most two.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusTailLower

namespace GrossCrossings.Directional.FrobeniusGcdMoment

/-- Uniform constant in the moment bound. -/
noncomputable def K (r : ℕ) : ℝ := 2 * 3 ^ r

theorem K_nonneg (r : ℕ) : 0 ≤ K r := by
  unfold K
  positivity

private lemma square_sum (q : ℕ) :
    (∑ i ∈ range q, 1 / ((i : ℝ) + 1) ^ 2) ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ range q,
        2 * (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = 2 * (1 / (((0 : ℕ) : ℝ) + 1) - 1 / ((q : ℝ) + 1)) := by
      rw [← Finset.mul_sum]
      exact congrArg (2 * ·) (sum_range_sub' (fun i => 1 / ((i : ℝ) + 1)) q)
    _ ≤ 2 := by
      rw [Nat.cast_zero, zero_add, div_one]
      linarith [show (0 : ℝ) ≤ 1 / ((q : ℝ) + 1) by positivity]

private noncomputable def term (q r t i : ℕ) : ℝ :=
  if (i : ℝ) + 1 ≤ Real.log (Nat.gcd q t) then (3 * ((i : ℝ) + 1)) ^ r else 0

private lemma term_nonneg (q r t i : ℕ) : 0 ≤ term q r t i := by
  unfold term
  split <;> positivity

private lemma pointwise (r t : ℕ) {q : ℕ} (hq : 0 < q) :
    (1 + Real.log (Nat.gcd q t)) ^ r ≤ K r + ∑ i ∈ range q, term q r t i := by
  have hg := Nat.gcd_pos_of_pos_left t hq
  have hg₁ : (1 : ℝ) ≤ Nat.gcd q t := by exact_mod_cast hg
  have hl := Real.log_nonneg hg₁
  by_cases h : Real.log (Nat.gcd q t) < 1
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => term_nonneg q r t i)
    have hh := pow_le_pow_left₀ (add_nonneg zero_le_one hl)
      (show 1 + Real.log (Nat.gcd q t) ≤ 3 by linarith) r
    exact hh.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2))
  · let x := Real.log (Nat.gcd q t)
    have hx : 1 ≤ x := le_of_not_gt h
    have hxq : x ≤ (q : ℝ) := by
      have h₁ := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Nat.gcd q t)
      have h₂ := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd hq (Nat.gcd_dvd_left q t))
      unfold x
      linarith
    have hi : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
    obtain ⟨i, hi'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊x⌋₊ ≠ 0)
    have hlx := Nat.floor_le hl
    change (⌊x⌋₊ : ℝ) ≤ x at hlx
    have hxu := Nat.lt_floor_add_one x
    rw [hi', Nat.cast_succ] at hlx hxu
    have hiq : i ∈ range q :=
      mem_range.mpr (Nat.cast_lt (α := ℝ) |>.mp (by linarith))
    apply le_add_of_nonneg_of_le (K_nonneg r)
    apply le_trans _ (single_le_sum (f := term q r t) (fun j _ => term_nonneg q r t j) hiq)
    unfold term
    rw [if_pos hlx]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one hl)
    change 1 + x ≤ _
    linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma band (r i : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ t ∈ range q, term q r t i) ≤
      (q : ℝ) * 3 ^ r * gcdWeak (r + 2) q * (1 / ((i : ℝ) + 1) ^ 2) := by
  have h₁ : 1 ≤ (i : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have h₀ : 0 < (i : ℝ) + 1 := by positivity
  calc
    _ = (q : ℝ) * 3 ^ r * (((i : ℝ) + 1) ^ (r + 2) * gcdTail q (i + 1)) *
          (1 / ((i : ℝ) + 1) ^ 2) := by
      unfold term gcdTail
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_pow, pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_gcdWeak (r + 2) hq h₁) (by positivity)) (by positivity)

/-- Control the logarithmic moment by the weak gcd tail two orders higher. -/
theorem sum_le (r : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ t ∈ range q, (1 + Real.log (Nat.gcd q t)) ^ r) ≤
      (q : ℝ) * K r * (1 + gcdWeak (r + 2) q) := by
  have hg := gcdWeak_nonneg (r + 2) hq
  calc
    _ ≤ ∑ t ∈ range q, (K r + ∑ i ∈ range q, term q r t i) :=
      sum_le_sum (fun t _ => pointwise r t hq)
    _ ≤ (q : ℝ) * K r + ∑ i ∈ range q,
        (q : ℝ) * 3 ^ r * gcdWeak (r + 2) q * (1 / ((i : ℝ) + 1) ^ 2) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, sum_comm]
      exact add_le_add_right (sum_le_sum fun i _ => band r i hq) _
    _ ≤ (q : ℝ) * K r + (q : ℝ) * 3 ^ r * gcdWeak (r + 2) q * 2 := by
      rw [← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (square_sum q) (by positivity)) _
    _ = _ := by
      unfold K
      ring

end GrossCrossings.Directional.FrobeniusGcdMoment
