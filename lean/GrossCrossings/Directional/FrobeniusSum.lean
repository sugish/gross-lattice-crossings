import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform sum over the large Frobenius scales

Section 3 of `frobenius-tail.md` uses the weight (1 + log J) / J for J ≥ 1.
A telescoping potential works on any finite subset of a geometric progression.
No endpoint or cardinality of that subset enters the bound.
-/

namespace GrossCrossings.Directional.FrobeniusSum

private noncomputable def potential (x : ℝ) : ℝ := -((2 + Real.log x) / x)

private lemma step {x r : ℝ} (hx : 0 < x) (hr : 1 < r) :
    (1 + Real.log x) / x ≤
      r / (r - 1) * (potential (x * r) - potential x) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr₁ : 0 < r - 1 := sub_pos.mpr hr
  unfold potential
  rw [Real.log_mul hx.ne' hr₀.ne']
  field_simp
  linarith [Real.log_le_sub_one_of_pos hr₀]

private lemma lower {x : ℝ} (hx : 1 ≤ x) : -2 ≤ potential x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  unfold potential
  apply neg_le_neg
  apply (div_le_iff₀ hx₀).mpr
  linarith [Real.log_le_sub_one_of_pos hx₀]

private lemma upper {x : ℝ} (hx : 1 ≤ x) : potential x ≤ 0 := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hl := Real.log_nonneg hx
  unfold potential
  exact neg_nonpos.mpr (by positivity)

/-- The logarithmic weight summed over an arbitrary finite selection of indices
above the cutoff is bounded by twice the geometric series factor. -/
theorem geometric_sum_le {r : ℝ} (hr : 1 < r) {J : ℕ → ℝ}
    (hpos : ∀ s, 0 < J s) (hstep : ∀ s, J (s + 1) = J s * r)
    (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ J s) :
    ∑ s ∈ S, (1 + Real.log (J s)) / J s ≤ 2 * (r / (r - 1)) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr₁ : 0 < r - 1 := sub_pos.mpr hr
  have hmono : Monotone J := monotone_nat_of_le_succ fun s => by
    rw [hstep]
    exact le_mul_of_one_le_right (hpos s).le hr.le
  by_cases he : S.Nonempty
  · let a := S.min' he
    let b := S.max' he + 1
    have ha : 1 ≤ J a := hS a (S.min'_mem he)
    have hab : a ≤ b :=
      (S.le_max' a (S.min'_mem he)).trans (Nat.le_succ _)
    have hsub : S ⊆ Finset.Ico a b := fun s hs =>
      Finset.mem_Ico.mpr ⟨S.min'_le s hs, Nat.lt_succ_of_le (S.le_max' s hs)⟩
    calc
      _ ≤ ∑ s ∈ Finset.Ico a b, (1 + Real.log (J s)) / J s := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro s hs _
        have hl := Real.log_nonneg (ha.trans (hmono (Finset.mem_Ico.mp hs).1))
        exact div_nonneg (by positivity) (hpos s).le
      _ ≤ ∑ s ∈ Finset.Ico a b,
          r / (r - 1) * (potential (J (s + 1)) - potential (J s)) := by
        apply Finset.sum_le_sum
        intro s _
        rw [hstep]
        exact step (hpos s) hr
      _ = r / (r - 1) * (potential (J b) - potential (J a)) := by
        rw [← Finset.mul_sum]
        exact congrArg (r / (r - 1) * ·) (Finset.sum_Ico_sub (fun s => potential (J s)) hab)
      _ ≤ 2 * (r / (r - 1)) := by
        rw [mul_comm (2 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [lower ha, upper (ha.trans (hmono hab))]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private lemma factor_le {n : ℕ} (hn : 0 < n) :
    2 * ((2 : ℝ) ^ (1 / (n : ℝ)) / ((2 : ℝ) ^ (1 / (n : ℝ)) - 1)) ≤ 6 * n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  let r := (2 : ℝ) ^ (1 / (n : ℝ))
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have h : 1 / 2 ≤ (r - 1) * n := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp
    calc
      _ ≤ Real.log 2 / n := div_le_div_of_nonneg_right h₂ (by positivity)
      _ = Real.log r := by
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ r - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hr)
  change 2 * (r / (r - 1)) ≤ 6 * n
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hr)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hn₁)]

/-- Uniform bound for all finite sets of large scales Jₛ = Y · 2^(s/n) / k.
It is independent of the first scale, the last scale, Y and k. -/
theorem sum_le {n : ℕ} (hn : 0 < n) {Y k : ℝ} (hY : 0 < Y) (hk : 0 < k)
    (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ Y * (2 : ℝ) ^ ((s : ℝ) / n) / k) :
    ∑ s ∈ S, (1 + Real.log (Y * (2 : ℝ) ^ ((s : ℝ) / n) / k)) /
      (Y * (2 : ℝ) ^ ((s : ℝ) / n) / k) ≤ 6 * n := by
  have hr : 1 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.one_lt_rpow (by norm_num) (by positivity)
  refine (geometric_sum_le (J := fun s => Y * (2 : ℝ) ^ ((s : ℝ) / n) / k)
    hr (fun _ => by positivity) ?_ S hS).trans (factor_le hn)
  intro s
  rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

end GrossCrossings.Directional.FrobeniusSum
