import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound for the dyadic row sum

For n coordinates, dominate the weight at the largest index by a
product of geometric weights with common ratio 1 - 1/(2 n).
The argument uses finite sums only.
-/

namespace GrossCrossings.Directional.FrobeniusBoxSum

open Finset

variable {ι : Type*} [Fintype ι]

/-- The deepest dyadic level of the box. -/
def peak (j : ι → ℕ) : ℕ := univ.sup j

theorem le_peak (j : ι → ℕ) (i : ι) : j i ≤ peak j :=
  le_sup (mem_univ i)

private theorem product_bound [Nonempty ι] (S : Finset (ι → ℕ)) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hpow : 1 / 2 ≤ r ^ Fintype.card ι) :
    (∑ j ∈ S, (1 : ℝ) / 2 ^ ((↑(∑ i, j i) : ℝ) / (Fintype.card ι : ℝ))) ≤
    (1 / (1 - r)) ^ Fintype.card ι := by
  classical
  let k := S.sup peak + 1
  let T := Fintype.piFinset (fun _ : ι => range k)
  have hST : S ⊆ T := by
    intro j hj
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.lt_succ_of_le ((le_peak j i).trans (le_sup hj)))
  have hs : ∑ a ∈ range k, r ^ a ≤ 1 / (1 - r) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hr hr')
  calc
    _ ≤ ∑ j ∈ S, ∏ i, r ^ j i := by
      apply sum_le_sum
      intro j _
      calc
        _ = ((1 : ℝ) / 2) ^ ((↑(∑ i, j i) : ℝ) / (Fintype.card ι : ℝ)) := by
          rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
        _ ≤ (r ^ Fintype.card ι) ^ ((↑(∑ i, j i) : ℝ) / (Fintype.card ι : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hpow (by positivity)
        _ = ∏ i, r ^ j i := by
          rw [← Real.rpow_natCast_mul hr, mul_div_cancel₀ _ (by positivity),
            Real.rpow_natCast, prod_pow_eq_pow_sum]
    _ ≤ ∑ j ∈ T, ∏ i, r ^ j i :=
      sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg hr _)
    _ = ∏ _i : ι, ∑ a ∈ range k, r ^ a :=
      sum_prod_piFinset (range k) (fun (_ : ι) a => r ^ a)
    _ ≤ _ := by
      rw [prod_const, card_univ]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr _) hs _

/-- The constant (2n)^n works for every finite set of dyadic boxes. -/
theorem sum_bound [Nonempty ι] (S : Finset (ι → ℕ)) :
    (∑ j ∈ S, (1 : ℝ) / 2 ^ ((↑(∑ i, j i) : ℝ) / (Fintype.card ι : ℝ))) ≤
    (2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let n := Fintype.card ι
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 0 < 2 * (n : ℝ) := by linarith
  let d : ℝ := 1 / (2 * n)
  have hd : 0 < d := one_div_pos.mpr hp
  have hd' : d ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have he : (n : ℝ) * d = 1 / 2 := by
    unfold d
    rw [← mul_div_assoc, div_eq_iff hp.ne']
    ring
  have hpow : (1 : ℝ) / 2 ≤ (1 - d) ^ n := by
    have hb := one_add_mul_le_pow (show -2 ≤ -d by linarith) n
    rw [mul_neg, he, ← sub_eq_add_neg (1 : ℝ) d] at hb
    linarith
  have ht := product_bound S (sub_nonneg.mpr hd') (sub_lt_self (1 : ℝ) hd) hpow
  rw [sub_sub_cancel, show 1 / d = 2 * n by unfold d; simp] at ht
  exact ht

theorem exists_sum_bound (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (ι → ℕ),
      (∑ j ∈ S, (1 : ℝ) / 2 ^ ((↑(∑ i, j i) : ℝ) / (Fintype.card ι : ℝ))) ≤ C :=
  ⟨(2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι, by positivity, sum_bound⟩

/-- The maximum is at least the average, so the same constant works. -/
theorem bound [Nonempty ι] (S : Finset (ι → ℕ)) :
    (∑ j ∈ S, (1 : ℝ) / 2 ^ peak j) ≤ (2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  refine le_trans ?_ (sum_bound S)
  apply sum_le_sum
  intro j _
  have h : (∑ i, j i) ≤ Fintype.card ι * peak j := by
    simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => le_peak j i)
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast h

theorem exists_bound (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (ι → ℕ),
      (∑ j ∈ S, (1 : ℝ) / 2 ^ peak j) ≤ C :=
  ⟨(2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι, by positivity, bound⟩

/-- For a positive divisor below the square-root cutoff, its prefactor
is at most one. -/
theorem small_divisor_bound [Nonempty ι] (S : Finset (ι → ℕ)) {k : ℕ} {Y : ℝ}
    (hk : 0 < k) (hkY : (k : ℝ) ^ 2 ≤ Y) :
    (∑ j ∈ S, (k : ℝ) / (Y * (2 : ℝ) ^ ((↑(∑ i, j i) : ℝ) / (Fintype.card ι : ℝ)))) ≤
    (2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY : (k : ℝ) ≤ Y := (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2).trans hkY
  have hy : 0 < Y := (Nat.cast_pos.mpr hk).trans_le hY
  refine le_trans ?_ (sum_bound S)
  apply sum_le_sum
  intro j _
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right hY (by positivity)

end GrossCrossings.Directional.FrobeniusBoxSum
