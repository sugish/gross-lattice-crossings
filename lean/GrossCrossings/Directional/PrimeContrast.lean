import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two separated classes in a finite sample

Only the separation hypothesis depends on the arithmetic application.
The comparison holds about every centre, including the empirical mean.
-/

namespace GrossCrossings.Directional.PrimeContrast

open Finset

variable {ι : Type*} {I A B : Finset ι}

private theorem energy (I : Finset ι) (x : ι → ℝ) (m : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (x i - x j)^2) ≤
    2 * (I.card : ℝ) * ∑ i ∈ I, (x i - m)^2 := by
  have h (i j : ι) : (x i - x j)^2 =
      (x i - m)^2 + (x j - m)^2 - 2 * (x i - m) * (x j - m) := by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  linarith [sq_nonneg ((∑ i ∈ I, x i) - (I.card : ℝ) * m)]

private theorem rows (d : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ d i j)
    (hB : B ⊆ I) {r : ℝ} (h : ∀ i ∈ A, ∀ j ∈ B, r ≤ d i j) :
    (A.card : ℝ) * B.card * r ≤ ∑ i ∈ A, ∑ j ∈ I, d i j := by
  calc
    _ = ∑ _i ∈ A, ∑ _j ∈ B, r := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, d i j := sum_le_sum fun i hi => sum_le_sum (h i hi)
    _ ≤ _ := sum_le_sum fun i _ =>
      sum_le_sum_of_subset_of_nonneg hB fun j _ _ => hd i j

/-- A division-free contrast bound for two disjoint subsets. -/
theorem contrast_mul (X Y : ι → ℝ) (ρ m n : ℝ)
    (hA : A ⊆ I) (hB : B ⊆ I) (hab : Disjoint A B)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, ρ^2 ≤ (X i - X j)^2 + (Y i - Y j)^2) :
    (A.card : ℝ) * B.card * ρ^2 ≤
      I.card * ∑ i ∈ I, ((X i - m)^2 + (Y i - n)^2) := by
  classical
  let d (i j : ι) := (X i - X j)^2 + (Y i - Y j)^2
  have hd (i j : ι) : 0 ≤ d i j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrev (i : ι) (hi : i ∈ B) (j : ι) (hj : j ∈ A) : ρ^2 ≤ d i j := by
    apply (hsep j hj i hi).trans_eq
    unfold d
    ring
  have h1 := add_le_add (rows d hd hB hsep) (rows d hd hA hrev)
  rw [← sum_union hab] at h1
  have h2 := h1.trans (sum_le_sum_of_subset_of_nonneg (union_subset hA hB)
    fun i _ _ => sum_nonneg fun j _ => hd i j)
  simp only [d, sum_add_distrib] at h2
  rw [sum_add_distrib]
  linarith [energy I X m, energy I Y n]

/-- The total squared deviation is at least the product of the two group
sizes times the squared separation divided by the sample size. -/
theorem contrast (X Y : ι → ℝ) (ρ m n : ℝ)
    (hA : A ⊆ I) (hB : B ⊆ I) (hab : Disjoint A B)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, ρ^2 ≤ (X i - X j)^2 + (Y i - Y j)^2) :
    (A.card : ℝ) * B.card * ρ^2 / I.card ≤
      ∑ i ∈ I, ((X i - m)^2 + (Y i - n)^2) := by
  by_cases he : I = ∅
  · simp [he]
  have hI : 0 < (I.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  rw [div_le_iff₀ hI, mul_comm _ (I.card : ℝ)]
  exact contrast_mul X Y ρ m n hA hB hab hsep

end GrossCrossings.Directional.PrimeContrast
