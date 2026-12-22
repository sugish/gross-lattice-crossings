import GrossCrossings.Directional.SignFiberWeak
import GrossCrossings.Directional.SignFiberInverse
import GrossCrossings.Directional.SignFiberCrossing

/-!
# Recovering the moment and the biased shape from the excess

The observable at cutoff two determines the full limiting law, including
its possible mass at infinity. The analytic inputs are the estimates for
the restricted and total moments.
-/

namespace GrossCrossings.Directional.SignFiberWindowLaw

open MeasureTheory Real Set Filter Topology SignFiberShape SignFiberWeak SignFiberProfile

variable {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
  {r : ℕ → ℕ} {T B D ε : ℕ → ℝ}

/-- Continuous tests on the compactified half-line. The finite part has
density q times the profile and the mass at infinity is 1 - q. -/
def WeakLaw (μ : ℕ → Measure ℝ) (q : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) → ∀ b : ℝ, Tendsto f atTop (𝓝 b) →
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop
      (𝓝 ((1 - q) * b + q * ∫ z in (0 : ℝ)..2, f z * density z))

private theorem score_of_excess (hr : Tendsto r atTop atTop) {y : ℝ}
    (he : Tendsto (fun n => SignFiberCrossing.C (r n) * T n) atTop (𝓝 y)) :
    Tendsto T atTop (𝓝 (y / A)) := by
  have hc : Tendsto (fun n => SignFiberCrossing.C (r n)) atTop (𝓝 A) := by
    have h := ((tendsto_natCast_div_add_atTop (-3 : ℝ)).comp hr).const_mul A
    rw [mul_one] at h
    simpa only [Function.comp_apply, A, SignFiberCrossing.C, div_mul_div_comm,
      sub_eq_add_neg] using h
  refine (he.div hc A_pos.ne').congr' ?_
  filter_upwards [hc.eventually_const_lt A_pos] with n hn
  rw [Pi.div_apply, mul_div_cancel_left₀ _ hn.ne']

/-- The excess uses the exact finite-order coefficient C. The estimate at two specifies which denominator D to report. -/
theorem of_excess (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hm : MomentInput μ r T)
    (hd : Estimates 2 r T B D ε) {y : ℝ} (hy : 0 ≤ y)
    (he : Tendsto (fun n => SignFiberCrossing.C (r n) * T n) atTop (𝓝 y)) :
    Tendsto D atTop (𝓝 (1 + y)) ∧ WeakLaw μ (y / (1 + y)) := by
  have ht := score_of_excess hd.grows he
  have hc : A * (y / A) = y := mul_div_cancel₀ y A_pos.ne'
  constructor
  · have hd' := (SignFiberFormula.finite_iff hd.grows (SignFiberInverse.approx hd)
      (y / A)).mpr ht
    change Tendsto D atTop (𝓝 (1 + A * (y / A))) at hd'
    rwa [hc] at hd'
  · have hq : y / (1 + y) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hfin : FiniteCDF μ (y / (1 + y)) := by
      intro a ha
      obtain ⟨_, _, _, h, hEq⟩ := hm a ha
      have hlim := finite_cdf ha h ht
      rw [hc] at hlim
      exact hlim.congr' (hEq.mono fun _ h' => h'.symm)
    exact fun _ hf _ hb => weak_of_cdf hs hq hfin hf hb

/-- With the denominator left existential as in MomentInput, no additional
moment estimate is needed. The selected denominator works at cutoff two. -/
theorem of_excess_input (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hm : MomentInput μ r T)
    {y : ℝ} (hy : 0 ≤ y)
    (he : Tendsto (fun n => SignFiberCrossing.C (r n) * T n) atTop (𝓝 y)) :
    (∃ B D ε, Estimates 2 r T B D ε ∧
      (∀ᶠ n in atTop, (μ n).real (Iic 2) = B n / D n) ∧ Tendsto D atTop (𝓝 (1 + y))) ∧
      WeakLaw μ (y / (1 + y)) := by
  obtain ⟨B', D', ε', hd, hEq⟩ := hm 2 (by norm_num)
  obtain ⟨hD, hw⟩ := of_excess hs hm hd hy he
  exact ⟨⟨B', D', ε', hd, hEq, hD⟩, hw⟩

/-- A single observable determines the whole weak limit. No common choice
of denominator across the cutoffs in MomentInput is required. -/
theorem of_two (hs : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ x) (hm : MomentInput μ r T)
    {q : ℝ} (ht : Tendsto (fun n => (μ n).real (Iic 2)) atTop (𝓝 q)) :
    WeakLaw μ q := by
  obtain ⟨B', D', ε', h, hEq⟩ := hm 2 (by norm_num)
  have hratio : Tendsto (fun n => B' n / D' n) atTop (𝓝 q) := ht.congr' hEq
  have hq : q ≤ 1 := by
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  intro f hf b hb
  rcases hq.eq_or_lt with he | hl
  · subst q
    have hg := (SignFiberInverse.infinite_iff_score h).mp hratio
    simpa using infinite_score hs hm hg hf hb
  · have hg := (SignFiberInverse.finite_iff_score h hl).mp hratio
    have hw := finite_score hs hm hg hf hb
    have ha : A * (q / ((1 - q) * A)) = q / (1 - q) := by
      rw [div_mul_eq_div_div, mul_div_cancel₀ _ A_pos.ne']
    have hq' : 0 < 1 - q := by linarith
    have he : q / (1 - q) / (1 + q / (1 - q)) = q := by
      rw [add_div_eq_mul_add_div _ _ hq'.ne', one_mul, sub_add_cancel,
        div_div_eq_mul_div, div_mul_cancel₀ _ hq'.ne', div_one]
    rwa [ha, he] at hw

end GrossCrossings.Directional.SignFiberWindowLaw
