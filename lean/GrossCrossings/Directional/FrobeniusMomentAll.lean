import GrossCrossings.Directional.FrobeniusComparison
import GrossCrossings.Directional.FrobeniusAverageMoment
import GrossCrossings.Directional.FrobeniusMomentFinish

/-!
# Two-sided critical moment bounds for every modulus

Keep the supported box weight until after summing over thresholds.
All constants depend on the dimension alone.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusMomentAll

open FrobeniusWitness FrobeniusDyadic FrobeniusBudget FrobeniusSupport
  FrobeniusBoxSum FrobeniusMoments

variable {ι : Type*} [Fintype ι] {q n : ℕ} {R Y : ℝ}

noncomputable def D (n : ℕ) : ℝ := 4 * (2 * c n) ^ n * 10 ^ n

noncomputable def base (n : ℕ) : ℝ := 2 * (2 * (n : ℝ)) ^ n

theorem D_pos (hn : 2 ≤ n) : 0 < D n := by
  have hc := c_pos (by omega : 0 < n)
  unfold D
  positivity

theorem base_nonneg (n : ℕ) : 0 ≤ base n := by
  unfold base
  positivity

private theorem normalize (n : ℕ) {Q T S U V : ℝ}
    (hn : 0 < n) (hq : 0 < Q) (hR : 0 < R) (hy : 0 < Y)
    (hY : R ^ n * Y ^ n * Q = (2 * c n) ^ n * Q ^ n)
    (hS : Q ^ n / 4 ≤ S) (hV : 0 ≤ V)
    (hU : U ≤ (2 * (n : ℝ)) ^ n)
    (hT : T ≤ 2 * 10 ^ n * Y ^ n * Q * U + 10 ^ n * Y ^ n * V) :
    R ^ n * T / S ≤ D n * (base n + V / Q) := by
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hc := c_pos hn
  rw [div_le_iff₀ hs]
  have h := hT.trans (add_le_add (mul_le_mul_of_nonneg_left hU (by positivity)) le_rfl)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hR.le _)).trans ?_
  calc
    _ = (R ^ n * Y ^ n * Q) * 10 ^ n * (base n + V / Q) := by
      unfold base
      field_simp
    _ = D n * (base n + V / Q) * (Q ^ n / 4) := by rw [hY]; unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by unfold D base; positivity)

theorem weak_le (hn : 2 ≤ Fintype.card ι) (hq : 1 < q)
    (hR : 0 < R) (hy : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι) :
    weak ι q R ≤ D (Fintype.card ι) * (base (Fintype.card ι) +
        (∑ t ∈ range q, ∑ j ∈ levels ι q, W Y (q.gcd t) j) / q) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hq₀ : 0 < q := by omega
  let S := levels ι q
  apply normalize _ (by omega) (by positivity) hR hy hY (FrobeniusSample.sample_lower hn hq₀)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => W_nonneg hy.le _ _) (bound S)
  have hp := card_partition hq₀ (tail ι q R) (fun _ ha => (mem_tail.mp ha).1.1)
  rw [hp, Nat.cast_sum]
  refine (sum_le_sum (s := S) (fun j _ => FrobeniusUnion.box_le hn hq hR hy hY j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := S) (t := range q)]
  simp_rw [← mul_sum]
  exact le_rfl

noncomputable def cost (n : ℕ) : ℝ := D n * (base n + FrobeniusAverageMoment.K n)

theorem cost_pos (hn : 2 ≤ n) : 0 < cost n :=
  mul_pos (D_pos hn) (add_pos_of_nonneg_of_pos (base_nonneg _) (FrobeniusAverageMoment.K_pos hn))

/-- Pay for each supported box only on the scales where it contributes. -/
theorem sum_le (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (N : ℕ) :
    ∑ i ∈ range N, weak ι q (2 ^ i) ≤ cost (Fintype.card ι) * (N + Real.log q) := by
  have hp : 0 < (q : ℝ) := by positivity
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
  obtain ⟨Y, hy, he⟩ := exists_Y (by omega : 0 < Fintype.card ι)
    (by omega : 0 < q) (show 0 < (1 : ℝ) by norm_num)
  simp only [one_pow, one_mul] at he
  have h (i : ℕ) : weak ι q (2 ^ i) ≤ D (Fintype.card ι) * (base (Fintype.card ι) +
      (∑ t ∈ range q, ∑ j ∈ levels ι q, W (Y / 2 ^ i) (q.gcd t) j) / q) := by
    refine weak_le hn hq (by positivity) (by positivity) ?_
    rw [← mul_pow, mul_div_cancel₀ _ (by positivity), he]
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← Finset.sum_div, cost, mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (D_pos hn).le
  refine add_le_add ?_ ((div_le_iff₀ hp).mpr ?_)
  · rw [mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) (base_nonneg _)
  · exact (FrobeniusAverageMoment.sum_le hn hq hy (levels ι q) N).trans_eq (by ring)

noncomputable def factor (n : ℕ) : ℝ := (Real.log 2)⁻¹ + 2 ^ n * cost n

theorem factor_pos (hn : 2 ≤ n) : 0 < factor n := by
  have := cost_pos hn
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold factor
  positivity

theorem grid_le (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (N : ℕ) :
    grid ι q N 2 ≤ factor (Fintype.card ι) * (N + Real.log q) := by
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : 0 ≤ Real.log q := ht.le.trans hl
  have hc := cost_pos hn
  rw [grid, factor, add_mul, mul_assoc (2 ^ Fintype.card ι : ℝ)]
  refine add_le_add ((le_inv_mul_iff₀ ht).mpr ?_) ?_
  · rw [mul_one]
    exact hl.trans (le_add_of_nonneg_left (by positivity))
  · exact (mul_le_mul_of_nonneg_left (sum_le hn hq N)
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))

/-- Both inequalities hold over the same ordered primitive sample for all
moduli greater than one. No auxiliary tail or convergence hypothesis. -/
theorem all_moduli (hn : 2 ≤ n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ q : ℕ, 1 < q →
      c₁ * Real.log q ≤ moment (Fin n) q ∧ moment (Fin n) q ≤ c₂ * Real.log q := by
  refine FrobeniusMomentFinish.uniform_mul hn (factor_pos hn) ?_
  intro q hq N
  simpa only [Fintype.card_fin] using grid_le (ι := Fin n) (by simpa using hn) hq N

end GrossCrossings.Directional.FrobeniusMomentAll
