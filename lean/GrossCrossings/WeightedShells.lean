import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Finite sums used in the passage from primitive dominance to the
weighted ordinary representation counts in Theorem 5.3. -/

namespace GrossCrossings.AllPairsReduction

/-- Ordinary counts obtained by assigning each nonzero vector its positive
integer content. The theorem using this sum assumes the decomposition for
the lattices under consideration. -/
def squareSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ h ∈ n.divisors.filter (fun h => h ^ 2 ∣ n), a (n / h ^ 2)

theorem squareSum_mono {a b : ℕ → ℕ} {B n : ℕ}
    (hab : ∀ k ∈ Finset.Icc 1 B, a k ≤ b k) (hn : n ∈ Finset.Icc 1 B) :
    squareSum a n ≤ squareSum b n := by
  obtain ⟨hpos, hB⟩ := Finset.mem_Icc.mp hn
  apply Finset.sum_le_sum
  intro h hh
  obtain ⟨hd, hsq⟩ := Finset.mem_filter.mp hh
  have hhpos : 0 < h := Nat.pos_of_mem_divisors hd
  apply hab _ (Finset.mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans hB⟩)
  exact Nat.div_pos (Nat.le_of_dvd hpos hsq) (pow_pos hhpos _)

/-- Each strict ordinary excess on the plateau contributes at least one.
All remaining terms are nonnegative under the dominance assumption. -/
theorem card_le_weightedSum_of_cutoff {p N : ℕ} (hN : 7 * p ≤ N)
    (r s : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Finset.Icc 1 N, 0 ≤ f n)
    (hflat : ∀ n ∈ Finset.Icc 1 (7 * p), f n = 1)
    (hdom : ∀ n ∈ Finset.Icc 1 N, s n ≤ r n) :
    (((Finset.Icc 1 (7 * p)).filter (fun n => s n < r n)).card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, f n * ((r n : ℝ) - (s n : ℝ)) := by
  let A := (Finset.Icc 1 (7 * p)).filter (fun n => s n < r n)
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨hn₁, by omega⟩
  calc
    (A.card : ℝ) = ∑ _n ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ A, f n * ((r n : ℝ) - (s n : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hplateau, hstrict⟩ := Finset.mem_filter.mp hn
      rw [hflat n hplateau, one_mul, le_sub_iff_add_le]
      exact_mod_cast (show 1 + s n ≤ r n by omega)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      exact mul_nonneg (hf n hn) (sub_nonneg.mpr (by exact_mod_cast hdom n hn))

theorem card_le_weightedSum {p : ℕ} (r s : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Finset.Icc 1 (1369 * p), 0 ≤ f n)
    (hflat : ∀ n ∈ Finset.Icc 1 (7 * p), f n = 1)
    (hdom : ∀ n ∈ Finset.Icc 1 (1369 * p), s n ≤ r n) :
    (((Finset.Icc 1 (7 * p)).filter (fun n => s n < r n)).card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 (1369 * p), f n * ((r n : ℝ) - (s n : ℝ)) :=
  card_le_weightedSum_of_cutoff (by omega) r s f hf hflat hdom

end GrossCrossings.AllPairsReduction
