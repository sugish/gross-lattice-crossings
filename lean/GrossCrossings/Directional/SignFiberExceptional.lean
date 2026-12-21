import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

/-!
# A bound for exceptional sign alignments

A column of signs aligned with an integer vector modulo its own modulus
forces that modulus to divide every difference of squared coordinates.
For any pairwise coprime family of such moduli, one unequal pair bounds
the entire product. No primitivity hypothesis is needed for this step.
-/

namespace GrossCrossings.Directional.SignFiberExceptional

open Finset

variable {ι ν : Type*}

/-- Squaring a signed minor removes both signs, even for an even modulus. -/
theorem square_dvd {N : ℕ} {a b c d : ℤ} (hc : c ^ 2 = 1) (hd : d ^ 2 = 1)
    (h : a * d ≡ b * c [ZMOD (N : ℤ)]) : (N : ℤ) ∣ a ^ 2 - b ^ 2 := by
  have hdiv : (N : ℤ) ∣ a * d - b * c := Int.modEq_iff_dvd.mp h.symm
  have he : a ^ 2 - b ^ 2 = (a * d - b * c) * (a * d + b * c) := by
    calc
      a ^ 2 - b ^ 2 = a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2 := by rw [hd, hc, mul_one, mul_one]
      _ = _ := by ring
  rw [he]
  exact dvd_mul_of_dvd_left hdiv _

/-- Combine the modular constraints for any finite subfamily of columns. -/
theorem product_dvd {T : Finset ν} {N : ν → ℕ} {n : ι → ℤ} {c : ν → ι → ℤ}
    (hp : (T : Set ν).Pairwise (fun v w => (N v).Coprime (N w)))
    (hc : ∀ v ∈ T, ∀ i, c v i ^ 2 = 1)
    (ha : ∀ v ∈ T, ∀ i j, n i * c v j ≡ n j * c v i [ZMOD (N v : ℤ)])
    (i j : ι) :
    ((∏ v ∈ T, N v : ℕ) : ℤ) ∣ n i ^ 2 - n j ^ 2 := by
  rw [Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime
    (fun _ hv _ hw hne => (hp hv hw hne).isCoprime)
    (fun v hv => square_dvd (hc v hv i) (hc v hv j) (ha v hv i j))

/-- Unequal absolute coordinates give a nonzero difference of squares. -/
theorem difference_ne {a b : ℤ} (h : |a| ≠ |b|) : a ^ 2 - b ^ 2 ≠ 0 := by
  intro he
  have hsq := sub_eq_zero.mp he
  rw [← Int.natAbs_sq a, ← Int.natAbs_sq b, Int.natCast_natAbs, Int.natCast_natAbs] at hsq
  apply h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · nlinarith [abs_nonneg a]
  · nlinarith [abs_nonneg b]

/-- The same unequal pair works simultaneously for all the moduli. -/
theorem exists_difference {T : Finset ν} {N : ν → ℕ} {n : ι → ℤ} {c : ν → ι → ℤ}
    (hp : (T : Set ν).Pairwise (fun v w => (N v).Coprime (N w)))
    (hc : ∀ v ∈ T, ∀ i, c v i ^ 2 = 1)
    (ha : ∀ v ∈ T, ∀ i j, n i * c v j ≡ n j * c v i [ZMOD (N v : ℤ)])
    (hn : ∃ i j, |n i| ≠ |n j|) :
    ∃ i j, n i ^ 2 - n j ^ 2 ≠ 0 ∧ ((∏ v ∈ T, N v : ℕ) : ℤ) ∣ n i ^ 2 - n j ^ 2 := by
  obtain ⟨i, j, hij⟩ := hn
  exact ⟨i, j, difference_ne hij, product_dvd hp hc ha i j⟩

/-- A nonzero difference of squares bounds every natural divisor. -/
theorem divisor_le {a b : ℤ} {P M : ℕ}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M)
    (hne : a ^ 2 - b ^ 2 ≠ 0) (hd : (P : ℤ) ∣ a ^ 2 - b ^ 2) :
    P ≤ M ^ 2 := by
  have h1 : a ^ 2 ≤ (M : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq a]
    exact_mod_cast Nat.pow_le_pow_left ha 2
  have h2 : b ^ 2 ≤ (M : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq b]
    exact_mod_cast Nat.pow_le_pow_left hb 2
  have h : (P : ℤ) ≤ (M : ℤ) ^ 2 := by
    calc
      (P : ℤ) ≤ |a ^ 2 - b ^ 2| := by
        apply Int.le_of_dvd (abs_pos.mpr hne)
        rcases le_total 0 (a ^ 2 - b ^ 2) with hpos | hneg
        · rwa [abs_of_nonneg hpos]
        · rwa [abs_of_nonpos hneg, dvd_neg]
      _ ≤ (M : ℤ) ^ 2 := abs_sub_le_iff.mpr
        ⟨(sub_le_self _ (sq_nonneg b)).trans h1, (sub_le_self _ (sq_nonneg a)).trans h2⟩
  exact_mod_cast h

/-- The entire aligned suffix has product at most the squared height.
The argument applies to any selected columns, in particular a suffix. -/
theorem product_le [Fintype ι] {T : Finset ν} {N : ν → ℕ} {n : ι → ℤ} {c : ν → ι → ℤ}
    (hp : (T : Set ν).Pairwise (fun v w => (N v).Coprime (N w)))
    (hc : ∀ v ∈ T, ∀ i, c v i ^ 2 = 1)
    (ha : ∀ v ∈ T, ∀ i j, n i * c v j ≡ n j * c v i [ZMOD (N v : ℤ)])
    (hn : ∃ i j, |n i| ≠ |n j|) :
    ∏ v ∈ T, N v ≤ (univ.sup fun i => (n i).natAbs) ^ 2 := by
  obtain ⟨i, j, hne, hd⟩ := exists_difference hp hc ha hn
  exact divisor_le (le_sup (f := fun k => (n k).natAbs) (mem_univ i))
    (le_sup (f := fun k => (n k).natAbs) (mem_univ j)) hne hd

end GrossCrossings.Directional.SignFiberExceptional
