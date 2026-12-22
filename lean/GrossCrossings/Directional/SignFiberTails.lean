import GrossCrossings.Directional.SignFiberTruncate
import GrossCrossings.Directional.SignTransition
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Exponential decay at both ends of the free-sign count

This is the implication in §3 of `poisson-fiber-law.md`. The only
prime asymptotic used is the one-sided bound `PrimeUpper` for each
fixed multiplier. The two limits as the multiplier varies, the choice
of a common cutoff, and the truncation estimates are proved here.
-/

namespace GrossCrossings.Directional.SignFiberTails

open Filter Topology Real Finset SignTransition SignFiberTilt
noncomputable section

/-- The first rate tends to zero as the auxiliary parameter decreases. -/
theorem lower_rate (d : ℝ) :
    Tendsto (fun v => f (v * d)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Continuous (fun v => f (v * d)) :=
    (continuous_mul_log.comp (continuous_const.add (continuous_id'.mul continuous_const))).sub
      (continuous_mul_log.comp (continuous_id'.mul continuous_const))
  simpa [f] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

/-- The second rate is exactly a difference quotient of x log x at d. -/
theorem upper_rate {d : ℝ} (hd : 0 < d) :
    Tendsto (fun v => log v + f (d / v)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + log d)) := by
  rw [add_comm 1 (log d)]
  refine (hasDerivAt_mul_log hd.ne').tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  change 0 < v at hv
  change v⁻¹ • ((d + v) * log (d + v) - d * log d) = _
  have he : 1 + d / v = (d + v) / v := by field_simp; ring
  rw [f, he, log_div (by positivity) hv.ne', log_div hd.ne' hv.ne', smul_eq_mul]
  field_simp
  ring

/-- The second rate has strictly negative limit at the critical root. -/
theorem upper_rate_neg {d : ℝ} (hd : 0 < d) (hroot : f d = log 2) :
    1 + log d < 0 := by
  obtain ⟨d₀, _, _, hu, _, _, _, hlog⟩ := root
  have he := hu d hd hroot
  subst d₀
  rw [log_mul (by norm_num) hd.ne'] at hlog
  have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h₂
  linarith

/-- A single small multiplier works for both ends of the sum. -/
private theorem choose_rates {d : ℝ} (hd : 0 < d) (hroot : f d = log 2) :
    ∃ c v : ℝ, 0 < c ∧ 4 * c ≤ log 2 ∧ 0 < v ∧ v < 1 ∧
      f (v * d) < c ∧ log v + f (d / v) < -3 * c := by
  let c := min (log 2 / 4) (-(1 + log d) / 4)
  have hn := upper_rate_neg hd hroot
  have hc : 0 < c := lt_min (by have := log_pos (by norm_num : (1 : ℝ) < 2); linarith)
    (by linarith)
  have hl : 4 * c ≤ log 2 := by linarith [show c ≤ log 2 / 4 from min_le_left _ _]
  have hr : 1 + log d < -3 * c := by
    linarith [show c ≤ -(1 + log d) / 4 from min_le_right _ _]
  have hev : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v ∧ v < 1 ∧
      f (v * d) < c ∧ log v + f (d / v) < -3 * c := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      (lower_rate d).eventually (gt_mem_nhds hc),
      (upper_rate hd).eventually (gt_mem_nhds hr)] with v hv h1 h2 h3
    exact ⟨hv, h1, h2, h3⟩
  obtain ⟨v, hv⟩ := hev.exists
  exact ⟨c, v, hc, hl, hv⟩

variable {ι : Type*} {I : Finset ι} {p a : ι → ℝ} {w c v δ : ℝ}

/-- Turn division by the cutoff weight into an additive cost in the exponent. -/
private theorem remove_weight {D m : ℕ} {x y B : ℝ}
    (hv : 0 < v) (hy : 0 < y) (h : v ^ D * x ≤ y)
    (hl : log y ≤ B * m) (hd : -(D : ℝ) * log v ≤ c * m) :
    x ≤ exp ((B + c) * m) := by
  calc
    x ≤ y / v ^ D := (le_div_iff₀' (pow_pos hv _)).mpr h
    _ = exp (log y - D * log v) := by rw [exp_sub, exp_log hy, exp_nat_mul, exp_log hv]
    _ ≤ _ := exp_le_exp.mpr (by linarith)

/-- A common coordinatewise comparison for the two generating products. -/
private theorem majorant (hp : ∀ i ∈ I, 0 < p i)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1 / (p i + 1))
    (ha' : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∏ i ∈ I, (t * (1 - a i) + u * a i) ≤ ∏ i ∈ I, (t + u / p i) := by
  apply Finset.prod_le_prod
  · intro i hi
    exact add_nonneg (mul_nonneg ht (sub_nonneg.mpr (ha' i hi).2))
      (mul_nonneg hu (ha i hi).1)
  intro i hi
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (ha i hi).1) ht).trans_eq (mul_one t)
  have hh := (ha i hi).2.trans (div_le_div_of_nonneg_left zero_le_one (hp i hi)
    (le_add_of_nonneg_right zero_le_one))
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hh hu

variable [DecidableEq ι]

/-- The strict cutoff in the paper is contained in the weak integer cutoff. -/
private theorem floor_cut (d : Finset ι → ℕ)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) (hw : 0 ≤ w) (hδ : 0 < δ) :
    (∑ J ∈ I.powerset with (d J : ℝ) < δ * I.card, mass I a J * w ^ J.card) ≤
      ∑ J ∈ I.powerset with d J ≤ ⌊δ * I.card⌋₊, mass I a J * w ^ J.card := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun J _ _ =>
    mul_nonneg (mass_nonneg _ ha _) (pow_nonneg hw _)
  intro J hJ
  obtain ⟨hm, hj⟩ := mem_filter.mp hJ
  exact mem_filter.mpr ⟨hm, (Nat.le_floor_iff (by positivity)).mpr hj.le⟩

/-- The two bounds of (2), before division by any probability of a tail event. -/
def Tails (I : Finset ι) (a : ι → ℝ) (w δ c : ℝ) : Prop :=
  (∑ J ∈ I.powerset with (J.card : ℝ) < δ * I.card,
    mass I a J * w ^ J.card) ≤ (2 : ℝ) ^ (I.card - 1) * exp (-c * I.card) ∧
  (∑ J ∈ I.powerset with ((I.card - J.card : ℕ) : ℝ) < δ * I.card,
    mass I a J * w ^ J.card) ≤ exp (-c * I.card)

/-- Finite version with explicit log product bounds at one auxiliary multiplier. -/
theorem finite_tails (hm : 4 ≤ I.card) (hp : ∀ i ∈ I, 0 < p i)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1 / (p i + 1)) (hw : 0 ≤ w)
    (hv : 0 < v) (hv' : v < 1) (hc : 0 < c) (hc' : 4 * c ≤ log 2)
    (h₁ : log (∏ i ∈ I, (1 + v * w / p i)) ≤ c * I.card)
    (h₂ : log (∏ i ∈ I, (v + w / p i)) ≤ -3 * c * I.card) :
    Tails I a w (c / (-log v)) c := by
  have hl : 0 < -log v := neg_pos.mpr (log_neg hv hv')
  let δ' := c / (-log v)
  let D := ⌊δ' * I.card⌋₊
  have hδ : 0 < δ' := div_pos hc hl
  have hD : -(D : ℝ) * log v ≤ c * I.card := by
    rw [neg_mul, ← mul_neg]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ δ' * I.card))
      hl.le).trans_eq ?_
    rw [mul_right_comm, show δ' * -log v = c from div_mul_cancel₀ c hl.ne']
  have ha' (i) (hi : i ∈ I) : 0 ≤ a i ∧ a i ≤ 1 := by
    have h := hp i hi
    exact ⟨(ha i hi).1, (ha i hi).2.trans
      ((div_le_one (by linarith : 0 < p i + 1)).mpr (by linarith))⟩
  constructor
  · refine (floor_cut card ha' hw hδ).trans ?_
    have hc₁ := SignFiberTruncate.few_successes D ha' hw hv.le hv'.le
    have hc₂ := majorant hp ha ha' zero_le_one (mul_nonneg hv.le hw)
    simp only [one_mul] at hc₂
    have hpos : 0 < ∏ i ∈ I, (1 + v * w / p i) :=
      prod_pos fun i hi => add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (mul_nonneg hv.le hw) (hp i hi).le)
    refine (remove_weight hv hpos (hc₁.trans hc₂) h₁ hD).trans ?_
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, ← exp_add, exp_le_exp,
      Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
    have hm' : (4 : ℝ) ≤ I.card := by exact_mod_cast hm
    have h₃ := mul_le_mul_of_nonneg_right hc' (by linarith : 0 ≤ (I.card : ℝ) - 1)
    nlinarith [mul_le_mul_of_nonneg_left hm' hc.le]
  · refine (floor_cut (fun J => I.card - J.card) ha' hw hδ).trans ?_
    have h := (SignFiberTruncate.few_failures D ha' hw hv.le hv'.le).trans
      (majorant hp ha ha' hv.le hw)
    have hpos : 0 < ∏ i ∈ I, (v + w / p i) :=
      prod_pos fun i hi => add_pos_of_pos_of_nonneg hv (div_nonneg hw (hp i hi).le)
    refine (remove_weight hv hpos h h₂ hD).trans (exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The analytic input, needed only as an upper bound. Use I n for the
prime indices at stage n, p i for prime i, and W n for the weight w.
This formulation includes subsequences of integer moment orders. -/
def PrimeUpper (I : ℕ → Finset ι) (p : ι → ℝ) (W : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ B : ℝ, f (q * d) < B → ∀ᶠ n in atTop,
    log (∏ i ∈ I n, (1 + q * W n / p i)) / ((I n).card : ℝ) ≤ B

omit [DecidableEq ι] in
theorem primeUpper_of_tendsto {I : ℕ → Finset ι} {W : ℕ → ℝ} {d : ℝ}
    (h : ∀ q : ℝ, 0 < q → Tendsto (fun n =>
      log (∏ i ∈ I n, (1 + q * W n / p i)) / ((I n).card : ℝ)) atTop (𝓝 (f (q * d)))) :
    PrimeUpper I p W d := by
  intro q hq B hB
  filter_upwards [(h q hq).eventually (gt_mem_nhds hB)] with n hn
  exact le_of_lt hn

/-- Given the fixed-multiplier input, one pair of positive constants gives
both bounds in (2), uniformly over all admissible local probabilities. -/
theorem two_tails {I : ℕ → Finset ι} {W : ℕ → ℝ} {d : ℝ}
    (hd : 0 < d) (hroot : f d = log 2)
    (hm : Tendsto (fun n => (I n).card) atTop atTop)
    (hp : ∀ i, 0 < p i) (hw : ∀ᶠ n in atTop, 0 ≤ W n)
    (hu : PrimeUpper I p W d) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ a : ι → ℝ,
      (∀ i ∈ I n, 0 ≤ a i ∧ a i ≤ 1 / (p i + 1)) → Tails (I n) a (W n) δ c := by
  obtain ⟨c, v, hc, hc', hv, hv', h₁, h₂⟩ := choose_rates hd hroot
  have hupper : f ((1 / v) * d) < -3 * c - log v := by
    rw [show 1 / v * d = d / v by ring]
    linarith
  refine ⟨c / (-log v), c, div_pos hc (neg_pos.mpr (log_neg hv hv')), hc, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 4), hw, hu v hv c h₁,
    hu (1/v) (by positivity) _ hupper] with n hn hW hl hr
  intro a ha
  have hm' : 0 < ((I n).card : ℝ) := Nat.cast_pos.mpr (by omega)
  apply finite_tails hn (fun i _ => hp i) ha hW hv hv' hc hc'
  · exact (div_le_iff₀ hm').mp hl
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
    rw [hprod, log_mul (pow_pos hv _).ne' hpos.ne', log_pow]
    linarith [(div_le_iff₀ hm').mp hr]

end
end GrossCrossings.Directional.SignFiberTails
