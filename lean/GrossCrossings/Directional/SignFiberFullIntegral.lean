import GrossCrossings.Directional.SignFiberAverageRows

/-!
# The all-free integral from the finite hit counts

The event with all signs free has no exterior sign representative to
pin. Count the ordered distinct hits in that event directly, then
divide by the same upper envelope as in the other rows. An empty
event contributes zero under Lean's division convention.
-/

namespace GrossCrossings.Directional.SignFiberFullIntegral

open Finset Real SignFiberAssembly SignFiberIntegrate SignFiberVerticalPattern

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The hit count is already taken modulo simultaneous reversal. -/
def full (N : ι → ℕ) (n : ℝ → ↥(event N univ) → ℕ) (u a : ℝ) (r : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..u*a, (6*s/π) *
    ((∑ q : ↥(event N univ), ((n s q).descFactorial r : ℝ)) / ((event N univ).card : ℝ))

private theorem point_bound {y m : ℕ} (r : ℕ) (hy : y ≤ 2 ^ (m - 1)) :
    (y.descFactorial r : ℝ) ≤ (2 : ℝ) ^ (m - 1) * w r ^ m := by
  have hpow : y.descFactorial r ≤ (2 ^ (m - 1)) ^ r :=
    (y.descFactorial_le_pow r).trans (Nat.pow_le_pow_left hy r)
  have he : (m - 1) * r ≤ (m - 1) + (r - 1) * m := by
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.succ_sub_one, Nat.mul_succ, add_comm, mul_comm (m - 1)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.sub_le m 1)) _
  have hc : (y.descFactorial r : ℝ) ≤ ((2 : ℝ) ^ (m - 1)) ^ r := by
    exact_mod_cast hpow
  refine hc.trans ?_
  rw [w, ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

/-- Supply the all-free field of SignFiberAverageRows.Realizes for
the actual average of the descending factorials. No probability
lower bound on the conditioning event is required. -/
theorem full_free (N : ι → ℕ) (n : ℝ → ↥(event N univ) → ℕ) (u a : ℝ) (r : ℕ)
    (hm : ∀ q, Measurable fun s ↦ n s q)
    (hn : ∀ s q, n s q ≤ 2 ^ ((univ : Finset ι).card - 1)) :
    ∃ F : ℝ → ℝ, Measurable F ∧
      (∀ s ∈ Set.Ioc 0 (u*a), 0 ≤ F s ∧ F s ≤ 1) ∧
      full N n u a r = ∫ s in (0 : ℝ)..u*a,
        weighted (M (univ : Finset ι) * w r ^ (univ : Finset ι).card) F s := by
  let B := M (univ : Finset ι) * w r ^ (univ : Finset ι).card
  let S := fun s ↦ (∑ q : ↥(event N univ), ((n s q).descFactorial r : ℝ)) /
    ((event N univ).card : ℝ)
  have hB : 0 < B := by unfold B M w; positivity
  have hS : Measurable S := by
    unfold S
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro q _
    exact (measurable_of_countable (fun y : ℕ ↦ (y.descFactorial r : ℝ))).comp (hm q)
  refine ⟨fun s ↦ S s / B, hS.div_const _, ?_, ?_⟩
  · intro s _
    have hs : 0 ≤ S s := by unfold S; positivity
    refine ⟨div_nonneg hs hB.le, (div_le_one hB).mpr ?_⟩
    by_cases hzero : (event N univ).card = 0
    · simpa only [S, hzero, Nat.cast_zero, div_zero] using hB.le
    have hcard : (0 : ℝ) < (event N univ).card := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ _q : ↥(event N univ), B :=
        sum_le_sum (fun q _ ↦ point_bound r (hn s q))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  · unfold full
    apply intervalIntegral.integral_congr
    intro s _
    change 6 * s / π * S s = 6 * s / π * B * (S s / B)
    rw [mul_assoc, mul_div_cancel₀ _ hB.ne']

end

end GrossCrossings.Directional.SignFiberFullIntegral
