import GrossCrossings.Directional.FrobeniusParts
import GrossCrossings.Directional.FrobeniusRepeated
import GrossCrossings.Directional.FrobeniusProduct

/-!
# An exponential moment for repeated prime factors

The last repeated power already supplies the needed exponential
in the nonnegative divisor majorant. Averaging the product gives the
prime-local series bounded in `FrobeniusRepeated`.
-/

namespace GrossCrossings.Directional.FrobeniusRepeated

open FrobeniusParts

private noncomputable def term (p j : ℕ) : ℝ :=
  if 1 ≤ j then Real.exp (j * Real.log p / 2) else 0

private theorem term_nonneg (p j : ℕ) : 0 ≤ term p j := by
  unfold term
  split <;> positivity

private theorem factor_majorant {q : ℕ} (hq : 0 < q) (t p : ℕ) :
    Real.exp ((((Nat.gcd q t).factorization p - 1 : ℕ) : ℝ) * Real.log p / 2) ≤
      1 + ∑ j ∈ Finset.range (q.factorization p), if p ^ (j + 1) ∣ t then term p j else 0 := by
  let n := (Nat.gcd q t).factorization p
  let f (j : ℕ) := if p ^ (j + 1) ∣ t then term p j else 0
  have hf : ∀ j ∈ Finset.range (q.factorization p), 0 ≤ f j := by
    intro j _
    exact ite_nonneg (term_nonneg p j) le_rfl
  by_cases h : 1 ≤ n - 1
  · have hn : n ≤ q.factorization p :=
      ((Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left t hq).ne' hq.ne').2
        (Nat.gcd_dvd_left q t)) p
    have hdiv : p ^ (n - 1 + 1) ∣ t := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact dvd_trans (Nat.ordProj_dvd _ _) (Nat.gcd_dvd_right q t)
    have hle := Finset.single_le_sum hf (show n - 1 ∈ Finset.range (q.factorization p) from
      Finset.mem_range.mpr (by omega))
    have hf' : f (n - 1) = Real.exp (((n - 1 : ℕ) : ℝ) * Real.log p / 2) := by
      simp only [f, hdiv, if_true, term, h]
    rw [hf'] at hle
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  · have hn : (Nat.gcd q t).factorization p - 1 = 0 := by change n - 1 = 0; omega
    rw [hn, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hf)

/-- Unnormalized moment over a complete residue system. -/
theorem x2_moment (q : ℕ) :
    (∑ t ∈ Finset.range q, Real.exp (X2 q t / 2)) ≤ (q : ℝ) * Real.exp 12 := by
  by_cases hq : 0 < q
  · calc
      _ ≤ ∑ t ∈ Finset.range q, ∏ p ∈ q.primeFactors, (1 + ∑ j ∈ Finset.range (q.factorization p),
          if p ^ (j + 1) ∣ t then term p j else 0) := by
        refine Finset.sum_le_sum ?_
        intro t _
        unfold X2
        rw [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
        apply Finset.prod_le_prod (by intros; positivity)
        intro p _
        simpa only [div_eq_mul_inv] using factor_majorant hq t p
      _ = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 + ∑ j ∈ Finset.range (q.factorization p),
          term p j / (p : ℝ) ^ (j + 1)) :=
        FrobeniusProduct.sum_prod hq term term_nonneg
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans ?_ (Real.exp_monotone (repeated_bound q q.factorization))
        rw [Real.exp_sum]
        refine Finset.prod_le_prod ?_ ?_
        · intro p _
          refine add_nonneg zero_le_one (Finset.sum_nonneg ?_)
          intro j _
          exact div_nonneg (term_nonneg p j) (by positivity)
        · intro p _
          rw [add_comm]
          exact Real.add_one_le_exp _
  · simp [show q = 0 by omega]

end GrossCrossings.Directional.FrobeniusRepeated
