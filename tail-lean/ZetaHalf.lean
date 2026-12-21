import Main

/-!
# No real zeta zero in the open strip

Remove the pole at one and identify the regular part on the right half-plane
using the Mellin transform of the fractional part, cut off below one.
This argument does not use the zero-location theorem.
-/

noncomputable section
namespace ZetaHalf
open MeasureTheory Filter Topology Set Asymptotics

/-- The cutoff makes the Mellin transform converge throughout Re s > 0
when evaluated at -s. -/
def remainder (x : ℝ) : ℂ := if 1 < x then ((x - ⌊x⌋₊ : ℝ) : ℂ) else 0

lemma bounded (x : ℝ) : ‖remainder x‖ ≤ 1 := by
  unfold remainder
  split
  · rename_i h
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one x]
  · simp

lemma loc : LocallyIntegrableOn remainder (Ioi 0) := by
  have hm : Measurable remainder := by
    unfold remainder
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hf : LocallyIntegrable remainder :=
    (locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using bounded x)
  exact hf.locallyIntegrableOn _

lemma atInfinity : remainder =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) :=
  isBigO_of_le _ fun x => by simpa using bounded x

lemma atOrigin (b : ℝ) : remainder =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  apply IsBigO.of_bound 1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht
  simp only [remainder, ite_eq_right (not_lt.mpr (le_of_lt ht)), norm_zero, one_mul]
  exact norm_nonneg _

def err (s : ℂ) : ℂ := mellin remainder (-s)

lemma conv {s : ℂ} (hs : 0 < s.re) : MellinConvergent remainder (-s) :=
  mellinConvergent_of_isBigO_rpow loc atInfinity (by simpa using hs)
    (atOrigin ((-s).re - 1)) (by linarith)

lemma diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ err s := by
  have h : DifferentiableAt ℂ (mellin remainder) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow loc atInfinity (by simpa using hs)
      (atOrigin ((-s).re - 1)) (by linarith)
  exact h.comp s (differentiableAt_id.neg)

lemma err_eq (s : ℂ) : err s =
    ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s - 1) • remainder t := by
  let f (t : ℝ) := (t : ℂ) ^ (-s - 1) • remainder t
  have h : (Ioi 1).indicator f = f := by
    ext t
    by_cases ht : 1 < t
    · exact indicator_of_mem ht f
    · rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht)]
      simp [f, remainder, ht]
  change (∫ t in Ioi (0 : ℝ), f t) = ∫ t in Ioi (1 : ℝ), f t
  conv_lhs => rw [← h]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

lemma abel {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ((s - 1)⁻¹ - err s) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖)
      =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    apply isBigO_of_le _; intro n
    simp [Nat.card_Icc]
  have hs' : (-s).re < -1 := by simpa using hs
  have hInt : (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt hs' zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, one_div]
  have hErr : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • remainder t) (Ioi 1) :=
    (conv (s := s) (by linarith)).mono_set (Ioi_subset_Ioi zero_le_one)
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' _ zero_le_one hs hO,
      ← hInt, err_eq, ← integral_sub (integrableOn_Ioi_cpow_of_lt hs' zero_lt_one) hErr]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 1 < t := ht
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hpow : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
    calc
      _ = (t : ℂ) ^ ((-s - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Complex.cpow_add _ _ h0, Complex.cpow_one]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.add_sub_cancel, remainder, ite_eq_left ht', Complex.ofReal_sub, Complex.ofReal_natCast,
    smul_eq_mul, show -(s + 1) = -s - 1 by ring]
  rw [hpow]
  ring

/-- The regular part extends the floor-integral identity past s = 1. -/
theorem regular {s : ℂ} (hs : 0 < s.re) : riemannZeta₀ s = 1 - s * err s := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ riemannZeta₀ U :=
    fun z _ => differentiable_riemannZeta₀.analyticAt z
  have hB : AnalyticOnNhd ℂ (fun z => 1 - z * err z) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_const _ |>.sub (differentiableAt_id.mul (diff hz))).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA hB
    (convex_halfSpace_re_gt 0).isPreconnected h2 ?_ hs
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
    (by simp : (1 : ℝ) < (2 : ℂ).re)] with t ht
  have ht' : 1 < t.re := ht
  have ht1 : t ≠ 1 := fun h => by simp [h] at ht'
  have h := abel ht'
  rw [riemannZeta_eq_inv_sub_add ht1] at h
  have he : (t - 1) * (t - 1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr ht1)
  linear_combination h + he

lemma err_nonneg (σ : ℝ) (h₀ : 0 < σ) : 0 ≤ (err σ).re := by
  have hC : MellinConvergent remainder (-(σ : ℂ)) := conv h₀
  unfold err mellin
  change 0 ≤ RCLike.re (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-(σ : ℂ) - 1) • remainder t)
  rw [← integral_re hC]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 ≤ ((t : ℂ) ^ (-(σ : ℂ) - 1) * remainder t).re
  have ht0 : 0 < t := ht
  rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht0.le]
  unfold remainder
  split
  · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (sub_nonneg.mpr (Nat.floor_le ht0.le))
  · simp

theorem real_negative {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) : (riemannZeta σ).re < 0 := by
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h₁.ne
  rw [riemannZeta_eq_inv_sub_add hne, regular (s := σ) h₀,
    show ((σ : ℂ) - 1)⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
  have hs : (σ - 1)⁻¹ + 1 = σ / (σ - 1) := by
    have he : (σ - 1) * (σ - 1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr h₁.ne)
    rw [div_eq_mul_inv]
    linear_combination -he
  linarith [div_neg_of_pos_of_neg h₀ (sub_neg.mpr h₁), mul_nonneg h₀.le (err_nonneg σ h₀)]

theorem real_nonzero {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) : riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have h := real_negative h₀ h₁
  simp [hz] at h

#print axioms regular
#print axioms real_negative
#print axioms real_nonzero

end ZetaHalf
end
