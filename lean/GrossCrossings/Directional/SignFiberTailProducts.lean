import GrossCrossings.Directional.SignFiberTails

/-!
# Bounds for both products before truncating the free-sign sum

The parameter v is common to both estimates. Their conclusions hold
simultaneously for every integer cutoff below the same positive proportion
of the number of coordinates, so the cutoff may be chosen later.
-/

namespace GrossCrossings.Directional.SignFiberTailProducts

open Filter Topology Real Finset SignTransition SignFiberTails

variable {ι : Type*} {p a : ι → ℝ}

private theorem compare {I : Finset ι} {t u v B c : ℝ} {D : ℕ}
    (hp : ∀ i, 0 < p i) (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1 / (p i + 1))
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v)
    (hD : -(D : ℝ) * log v ≤ c * I.card)
    (hB : log (∏ i ∈ I, (t + u / p i)) ≤ B * I.card) :
    (∏ i ∈ I, (t * (1 - a i) + u * a i)) / v ^ D ≤ exp ((B + c) * I.card) := by
  have hl (i) (hi : i ∈ I) : a i ≤ 1 :=
    (ha i hi).2.trans ((div_le_one (by linarith [hp i] : 0 < p i + 1)).mpr
      (le_add_of_nonneg_left (hp i).le))
  have h : ∏ i ∈ I, (t * (1 - a i) + u * a i) ≤ ∏ i ∈ I, (t + u / p i) := by
    refine Finset.prod_le_prod (fun i hi =>
      add_nonneg (mul_nonneg ht.le (sub_nonneg.mpr (hl i hi)))
        (mul_nonneg hu (ha i hi).1)) ?_
    intro i hi
    have hu' := mul_le_mul_of_nonneg_left ((ha i hi).2.trans
      (div_le_div_of_nonneg_left zero_le_one (hp i) (le_add_of_nonneg_right zero_le_one))) hu
    rw [← mul_div_assoc, mul_one] at hu'
    exact add_le_add ((mul_le_mul_of_nonneg_left (sub_le_self 1 (ha i hi).1)
      ht.le).trans_eq (mul_one t)) hu'
  have hpos : 0 < ∏ i ∈ I, (t + u / p i) :=
    prod_pos fun i _ => add_pos_of_pos_of_nonneg ht (div_nonneg hu (hp i).le)
  refine (div_le_div_of_nonneg_right h (pow_pos hv D).le).trans ?_
  rw [← log_le_log_iff (div_pos hpos (pow_pos hv D)) (exp_pos _),
    log_div hpos.ne' (pow_pos hv D).ne', log_pow, log_exp]
  linarith

/-- Uniform bounds for the two generating products divided by the
cutoff weight. This uses the same fixed-multiplier input as `two_tails`. -/
theorem two_products {I : ℕ → Finset ι} {W : ℕ → ℝ} {d : ℝ}
    (hd : 0 < d) (hroot : f d = log 2)
    (hm : Tendsto (fun n => (I n).card) atTop atTop)
    (hp : ∀ i, 0 < p i) (hw : ∀ᶠ n in atTop, 0 ≤ W n)
    (hu : PrimeUpper I p W d) :
    ∃ δ c v : ℝ, 0 < δ ∧ 0 < c ∧ 0 < v ∧ v ≤ 1 ∧ ∀ᶠ n in atTop,
      ∀ a : ι → ℝ, (∀ i ∈ I n, 0 ≤ a i ∧ a i ≤ 1 / (p i + 1)) →
      ∀ D : ℕ, (D : ℝ) < δ * (I n).card →
        (∏ i ∈ I n, (1 - a i + v * W n * a i)) / v ^ D ≤
          2 ^ ((I n).card - 1) * exp (-c * (I n).card) ∧
        (∏ i ∈ I n, (v * (1 - a i) + W n * a i)) / v ^ D ≤
          exp (-c * (I n).card) := by
  let c := min (log 2 / 4) (-(1 + log d) / 4)
  have hneg := upper_rate_neg hd hroot
  have hc : 0 < c := lt_min (div_pos (log_pos (by norm_num)) (by norm_num))
    (div_pos (neg_pos.mpr hneg) (by norm_num))
  have hl : 4 * c ≤ log 2 := by linarith [show c ≤ log 2 / 4 from min_le_left _ _]
  have hr : 1 + log d < -3 * c := by
    linarith [show c ≤ -(1 + log d) / 4 from min_le_right _ _]
  have hev : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v ∧ v < 1 ∧
      f (v * d) < c ∧ log v + f (d / v) < -3 * c := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      (lower_rate d).eventually (gt_mem_nhds hc),
      (upper_rate hd).eventually (gt_mem_nhds hr)] with v hv h1 h2 h3
    exact ⟨hv, h1, h2, h3⟩
  obtain ⟨v, hv, hv', h₁, h₂⟩ := hev.exists
  have hvl : 0 < -log v := neg_pos.mpr (log_neg hv hv')
  have hupper : f ((1 / v) * d) < -3 * c - log v := by
    rw [show 1 / v * d = d / v by ring]
    linarith
  refine ⟨c / (-log v), c, v, div_pos hc hvl, hc, hv, hv'.le, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 4), hw, hu v hv c h₁,
    hu (1/v) (by positivity) _ hupper] with n hn hW hleft hright
  intro a ha D hD
  have hcost : -(D : ℝ) * log v ≤ c * (I n).card := by
    rw [neg_mul, ← mul_neg]
    refine (mul_le_mul_of_nonneg_right hD.le hvl.le).trans_eq ?_
    rw [mul_right_comm, div_mul_cancel₀ c hvl.ne']
  have hm' : 0 < ((I n).card : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have h := compare hp ha zero_lt_one (mul_nonneg hv.le hW) hv hcost
      ((div_le_iff₀ hm').mp hleft)
    simp only [one_mul] at h
    refine h.trans ?_
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, ← exp_add, exp_le_exp,
      Nat.cast_sub (by omega : 1 ≤ (I n).card), Nat.cast_one]
    have hm4 : (4 : ℝ) ≤ (I n).card := by exact_mod_cast hn
    have h₃ := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ ((I n).card : ℝ) - 1)
    nlinarith [mul_le_mul_of_nonneg_left hm4 hc.le]
  · have hprod : ∏ i ∈ I n, (v + W n / p i) =
        v ^ (I n).card * ∏ i ∈ I n, (1 + 1 / v * W n / p i) := by
      rw [← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := hp i
      field_simp
    have hpos : 0 < ∏ i ∈ I n, (1 + 1 / v * W n / p i) := by
      refine prod_pos fun i _ => ?_
      have := hp i
      positivity
    have hb : log (∏ i ∈ I n, (v + W n / p i)) ≤ -3 * c * (I n).card := by
      rw [hprod, log_mul (pow_pos hv _).ne' hpos.ne', log_pow]
      linarith [(div_le_iff₀ hm').mp hright]
    exact (compare hp ha hv hW hv hcost hb).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

end GrossCrossings.Directional.SignFiberTailProducts
