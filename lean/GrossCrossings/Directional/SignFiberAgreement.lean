import GrossCrossings.Directional.SignFiberTruncate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Agreement of two independent fair sign rows

The uniform pair of Boolean sign rows is equivalent to the first row
and a uniform subset of coordinates. Applying the two endpoint estimates
at v = 1/3 bounds the probability of at most a quarter agreements or
at most a quarter disagreements by 2 (8/9)^m.
-/

namespace GrossCrossings.Directional.SignFiberAgreement

open Finset GrossCrossings.Directional.SignFiberTilt
  GrossCrossings.Directional.SignFiberTruncate
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Coordinates with equal signs. -/
def agreement (x y : ι → Bool) : Finset ι := univ.filter fun i => x i = y i

variable [DecidableEq ι]

/-- Given the first row, the set of agreements determines the second row. -/
def pairEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × Finset ι) where
  toFun z := (z.1, agreement z.1 z.2)
  invFun z := (z.1, fun i => if i ∈ z.2 then z.1 i else !(z.1 i))
  left_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext rfl ?_
    funext i
    simp only [agreement, mem_filter, mem_univ, true_and]
    cases x i <;> cases y i <;> decide
  right_inv := by
    rintro ⟨x, J⟩
    refine Prod.ext rfl ?_
    ext i
    simp only [agreement, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ J <;> cases x i <;> simp [hi]

/-- Count all ordered pairs whose agreement set belongs to an arbitrary event. -/
theorem event_count (B : Finset (Finset ι)) :
    #{z : (ι → Bool) × (ι → Bool) | agreement z.1 z.2 ∈ B} =
      Fintype.card (ι → Bool) * B.card := by
  rw [← card_univ, ← card_product]
  apply card_equiv (pairEquiv ι)
  intro z
  simp [pairEquiv]

/-- Uniform agreement sets have the product law with all parameters 1/2. -/
theorem uniform (B : Finset (Finset ι)) :
    (#{z : (ι → Bool) × (ι → Bool) | agreement z.1 z.2 ∈ B} : ℝ) /
        Fintype.card ((ι → Bool) × (ι → Bool)) =
      ∑ J ∈ B, mass univ (fun _ : ι => 1/2) J := by
  have hc : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool]
  have h : 1 - (1:ℝ)/2 = 1/2 := by norm_num
  simp only [event_count, Fintype.card_prod, hc, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mass, h, ite_self, prod_const, card_univ, sum_const, nsmul_eq_mul,
    div_pow, one_pow]
  field_simp

private theorem remove_weight {m D : ℕ} (hD : 4 * D ≤ m) {x : ℝ}
    (hx : (1/3 : ℝ)^D * x ≤ (2/3 : ℝ)^m) : x ≤ (8/9 : ℝ)^m := by
  have hu : (3/4 : ℝ)^m ≤ (1/3 : ℝ)^D := calc
    _ ≤ (3/4 : ℝ)^(4 * D) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
    _ ≤ (1/3 : ℝ)^D := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1/3 : ℝ)^D)).mp
  refine hx.trans ?_
  calc
    _ = (3/4 : ℝ)^m * (8/9 : ℝ)^m := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)

omit [Fintype ι] in
/-- Both truncated tails of the fair product law, for any 4D ≤ m. -/
theorem tails (I : Finset ι) {D : ℕ} (hD : 4 * D ≤ I.card) :
    (∑ J ∈ I.powerset with J.card ≤ D, mass I (fun _ => 1/2) J) ≤ (8/9 : ℝ)^I.card ∧
    (∑ J ∈ I.powerset with I.card - J.card ≤ D, mass I (fun _ => 1/2) J) ≤
      (8/9 : ℝ)^I.card := by
  have hp : ∀ _i ∈ I, 0 ≤ (1/2 : ℝ) ∧ (1/2 : ℝ) ≤ 1 := by norm_num
  have hw : 0 ≤ (1 : ℝ) := zero_le_one
  have hv : 0 ≤ (1/3 : ℝ) := by norm_num
  have hv' : (1/3 : ℝ) ≤ 1 := by norm_num
  constructor
  · apply remove_weight hD
    have h₀ : (1:ℝ) - 1/2 + 1/3 * (1/2) = 2/3 := by norm_num
    simpa only [one_pow, mul_one, h₀, prod_const] using few_successes D hp hw hv hv'
  · apply remove_weight hD
    have h₁ : (1:ℝ)/3 * (1 - 1/2) + 1 * (1/2) = 2/3 := by norm_num
    simpa only [one_pow, mul_one, h₁, prod_const] using few_failures D hp hw hv hv'

/-- A uniformly sampled two-row sign array has exponentially small probability
of agreement or disagreement on at most one quarter of the coordinates. -/
theorem pair_tail (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (#{z : (ι → Bool) × (ι → Bool) |
        (agreement z.1 z.2).card ≤ Fintype.card ι / 4 ∨
        Fintype.card ι - (agreement z.1 z.2).card ≤ Fintype.card ι / 4} : ℝ) /
      Fintype.card ((ι → Bool) × (ι → Bool)) ≤ 2 * (8/9 : ℝ)^Fintype.card ι := by
  let m := Fintype.card ι
  let B := univ.filter fun J : Finset ι => J.card ≤ m / 4 ∨ m - J.card ≤ m / 4
  have h := uniform B
  simp only [B, mem_filter, mem_univ, true_and] at h
  rw [h, two_mul]
  obtain ⟨h₀,h₁⟩ := tails (univ : Finset ι) (D := m / 4) (by rw [card_univ]; exact Nat.mul_div_le m 4)
  simp only [powerset_univ, card_univ] at h₀ h₁
  refine le_trans ?_ (add_le_add h₀ h₁)
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun J _ => ?_
  have hn : 0 ≤ mass univ (fun _ : ι => 1/2) J := mass_nonneg _ (by norm_num) _
  dsimp only [m] at *
  split_ifs <;> first | linarith | tauto

end
end GrossCrossings.Directional.SignFiberAgreement
