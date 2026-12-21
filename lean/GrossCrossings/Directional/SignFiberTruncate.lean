import GrossCrossings.Directional.SignFiberTilt

/-!
# Two endpoint truncations of a Bernoulli product

The same power bound applies to the number of successes and the number
of failures.  For the original horizontal law with parameters 1 / (N i + 1)
only coordinatewise lower bounds N i ≥ p i > 0 are needed.
-/

namespace GrossCrossings.Directional.SignFiberTruncate

open Finset GrossCrossings.Directional.SignFiberTilt
noncomputable section

variable {ι : Type*} [DecidableEq ι]
variable {I J : Finset ι} {α N p : ι → ℝ} {w v : ℝ}

/-- Separate the success factors from the failure factors. -/
theorem mass_split (α : ι → ℝ) (hJ : J ⊆ I) :
    mass I α J = (∏ i ∈ J, α i) * ∏ i ∈ I \ J, (1 - α i) := by
  unfold mass
  rw [← prod_sdiff hJ, mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => if_pos hi
  · exact prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2

/-- Bivariate generating product, with no sign restrictions on its variables. -/
theorem mixed_product (I : Finset ι) (α : ι → ℝ) (w v : ℝ) :
    ∑ J ∈ I.powerset, mass I α J * w ^ J.card * v ^ (I.card - J.card) =
      ∏ i ∈ I, (v * (1 - α i) + w * α i) := by
  simp_rw [add_comm (v * _) (w * _)]
  rw [prod_add]
  refine sum_congr rfl fun J hJ => ?_
  have h := mem_powerset.mp hJ
  rw [mass_split α h, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
    card_sdiff_of_subset h]
  ring

private theorem cut (D : ℕ) (d : Finset ι → ℕ)
    (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1) (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v ^ D * (∑ J ∈ I.powerset with d J ≤ D, mass I α J * w ^ J.card) ≤
      ∑ J ∈ I.powerset, mass I α J * w ^ J.card * v ^ d J := by
  rw [mul_comm, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun J => d J ≤ D) I.powerset) ?_)
  · refine sum_le_sum fun J h => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv hv' (mem_filter.mp h).2)
      (mul_nonneg (mass_nonneg α hα J) (pow_nonneg hw _))
  · intro J _ _
    exact mul_nonneg (mul_nonneg (mass_nonneg α hα J) (pow_nonneg hw _)) (pow_nonneg hv _)

/-- Exponential bound near the empty subset. -/
theorem few_successes (D : ℕ) (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v ^ D * (∑ J ∈ I.powerset with J.card ≤ D, mass I α J * w ^ J.card) ≤
      ∏ i ∈ I, (1 - α i + v * w * α i) := by
  refine (cut D card hα hw hv hv').trans_eq ?_
  have h := mixed_product I α (v * w) 1
  simp only [one_pow, mul_one, one_mul, mul_pow] at h
  rw [← h]
  refine sum_congr rfl fun J _ => ?_
  ring

/-- Exponential bound near the full subset. -/
theorem few_failures (D : ℕ) (hα : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v ^ D * (∑ J ∈ I.powerset with I.card - J.card ≤ D, mass I α J * w ^ J.card) ≤
      ∏ i ∈ I, (v * (1 - α i) + w * α i) :=
  (cut D (fun J => I.card - J.card) hα hw hv hv').trans_eq (mixed_product I α w v)

omit [DecidableEq ι] in
private theorem comparison (hN : ∀ i ∈ I, 0 < p i ∧ p i ≤ N i)
    (hw : 0 ≤ w) (hv : 0 ≤ v) :
    ∏ i ∈ I, (v * (1 - prob N 1 i) + w * prob N 1 i) ≤ ∏ i ∈ I, (v + w / p i) := by
  apply prod_le_prod
  · intro i hi
    obtain ⟨h₀, h₁⟩ := hN i hi
    obtain ⟨ha, hb⟩ := prob_bounds (h₀.le.trans h₁) (by norm_num : (0 : ℝ) < 1)
    exact add_nonneg (mul_nonneg hv (sub_nonneg.mpr hb)) (mul_nonneg hw ha)
  · intro i hi
    obtain ⟨h₀, h₁⟩ := hN i hi
    refine add_le_add ?_ ?_
    · have ha := (prob_bounds (h₀.le.trans h₁) (by norm_num : (0 : ℝ) < 1)).1
      exact (mul_le_mul_of_nonneg_left (sub_le_self 1 ha) hv).trans_eq (mul_one v)
    · unfold prob
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left hw h₀ (by linarith)

/-- Upper product for at most D horizontal coordinates. -/
theorem few_horizontal (D : ℕ) (hN : ∀ i ∈ I, 0 < p i ∧ p i ≤ N i)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v ^ D * (∑ J ∈ I.powerset with J.card ≤ D, mass I (prob N 1) J * w ^ J.card) ≤
      ∏ i ∈ I, (1 + v * w / p i) := by
  have hα := fun i hi => prob_bounds ((hN i hi).1.le.trans (hN i hi).2)
    (by norm_num : (0 : ℝ) < 1)
  refine (few_successes D hα hw hv hv').trans ?_
  simpa only [one_mul] using comparison hN (mul_nonneg hv hw) (by norm_num : (0 : ℝ) ≤ 1)

/-- Upper product for at most D nonhorizontal coordinates. -/
theorem few_nonhorizontal (D : ℕ) (hN : ∀ i ∈ I, 0 < p i ∧ p i ≤ N i)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v ^ D * (∑ J ∈ I.powerset with I.card - J.card ≤ D,
      mass I (prob N 1) J * w ^ J.card) ≤ ∏ i ∈ I, (v + w / p i) := by
  have hα := fun i hi => prob_bounds ((hN i hi).1.le.trans (hN i hi).2)
    (by norm_num : (0 : ℝ) < 1)
  exact (few_failures D hα hw hv hv').trans (comparison hN hw hv)

end
end GrossCrossings.Directional.SignFiberTruncate
