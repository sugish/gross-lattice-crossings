import GrossCrossings.Directional.LensCluster46Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # A central limit theorem for the arithmetic correction

For an odd prime `p`, take `A` uniformly from `1,...,p^h`. Center the
arithmetic correction at `h/2` and divide by `sqrt (h*(p+1)/(12*(p-1)))`.
Every fixed finite change to the correction has the same limiting law.
This is a statement about the optimized arithmetic obstruction only.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCluster46

open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {p h n : ℕ}

theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem wave_diff (t x y : ℝ) : ‖wave t x - wave t y‖ ≤ |t| * |x-y| := by
  have he : wave t x - wave t y = (wave t (x-y)-1)*wave t y := by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, wave_norm, mul_one, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The contribution from each exceptional point is at most `2/n`. -/
theorem fourier_error (n : ℕ) (s : Finset ℕ) (f g : ℕ → ℝ) (t : ℝ)
    {R : ℝ} (hr : 0 ≤ R)
    (he : ∀ j ∈ range n, j ∉ s → ‖wave t (f j) - wave t (g j)‖ ≤ R) :
    ‖fourier n f t - fourier n g t‖ ≤ R + 2*((s.card:ℝ)/n) := by
  by_cases hn : n = 0
  · simpa [hn, fourier] using hr
  let d (j : ℕ) := wave t (f j) - wave t (g j)
  have hs : (∑ j ∈ range n, ‖d j‖) ≤ n*R + (s.card:ℝ)*2 := by
    calc
      _ ≤ ∑ j ∈ range n, (R + if j ∈ s then (2:ℝ) else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases h : j ∈ s
        · rw [if_pos h]
          exact (norm_sub_le _ _).trans (by rw [wave_norm, wave_norm]; linarith)
        · rw [if_neg h, add_zero]
          exact he j hj h
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
          card_range, nsmul_eq_mul, nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (card_le_card inter_subset_right)) (by norm_num))
  rw [fourier, fourier, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [div_le_iff₀ hn']
  apply ((norm_sum_le (range n) d).trans hs).trans
  exact le_of_eq (by field_simp)

def blur (p h : ℕ) (t : ℝ) : ℝ := |t| * ((((cutoff p h : ℝ)+1) / Real.sqrt h) / scale p)

theorem blur_zero (hp : p.Prime) (t : ℝ) :
    Tendsto (fun h => blur p h t) atTop (𝓝 0) := by
  simpa [blur] using ((cutoff_scaled hp).div_const (scale p)).const_mul |t|

theorem good_wave (hp : p.Prime) (hp3 : 3 ≤ p) {j : ℕ} (hj : j < p^h)
    (hg : j ∉ bad p h (cutoff p h)) (t : ℝ) :
    ‖wave t (normalized p h (correction p (j+1))) - wave t (digitSample p h j)‖ ≤
      blur p h t := by
  have hres : (p-1)*(h+2) ≤ residue p (cutoff p h) j :=
    le_of_not_gt fun he => hg (mem_filter.mpr ⟨mem_range.mpr hj,he⟩)
  apply (wave_diff t _ _).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  rw [digitSample, normalized_eq, normalized_eq, ← mul_sub, ← sub_div, sub_sub_sub_cancel_right,
    abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_pos (scale_pos hp)]
  rw [← mul_div_assoc, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (correction_error hp hp3 hj hres)
    (Real.sqrt_nonneg _)) (scale_pos hp).le

theorem expanded_fraction_zero (hp : p.Prime) (hp3 : 3 ≤ p) (N : ℕ) :
    Tendsto (fun h => ((bad p h (cutoff p h) ∪ range N).card : ℝ) / (p^h : ℕ)) atTop
      (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => ((p^h:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
  have hN : Tendsto (fun h => (N:ℝ)/(p^h:ℕ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hu := (bad_fraction_zero hp hp3).add hN
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with h
    positivity
  · filter_upwards with h
    unfold badFraction
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (card_union_le (bad p h (cutoff p h)) (range N)).trans_eq (by rw [card_range])

theorem arithmetic_char_limit (hp : p.Prime) (hp3 : 3 ≤ p) {F : ℕ → ℝ}
    (hF : F =ᶠ[atTop] correction p) (t : ℝ) :
    Tendsto (fun h => fourier (p^h) (fun j => normalized p h (F (j+1))) t)
      atTop (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hF
  have hu := (blur_zero hp t).add ((expanded_fraction_zero hp hp3 N).const_mul 2)
  rw [mul_zero, add_zero] at hu
  have hs : Tendsto (fun h => ‖fourier (p^h) (fun j => normalized p h (F (j+1))) t -
      fourier (p^h) (digitSample p h) t‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards with h using norm_nonneg _
    · filter_upwards with h
      apply fourier_error
      · have := scale_pos hp
        unfold blur
        positivity
      · intro j hj hg
        have h₁ : j ∉ bad p h (cutoff p h) := fun hbad => hg (mem_union_left _ hbad)
        have h₂ : N ≤ j := le_of_not_gt fun hlt => hg (mem_union_right _ (mem_range.mpr hlt))
        rw [hN (j+1) (by omega)]
        exact good_wave hp hp3 (mem_range.mp hj) h₁ t
  have hs' := (tendsto_zero_iff_norm_tendsto_zero.mpr hs).add (digit_char_limit hp t)
  simpa only [sub_add_cancel, zero_add] using hs'

/-- Uniform `A = j+1` on the full block, allowing any finite changes to `X`. -/
theorem arithmetic_clt [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) {F : ℕ → ℝ}
    (hF : F =ᶠ[atTop] correction p) :
    TendstoInDistribution (Ω := fun h => Fin (p^h))
      (fun h j => normalized p h (F (j.val+1))) atTop (id : ℝ → ℝ)
      (fun h => uniform (p^h)) (gaussianReal 0 1) where
  forall_aemeasurable _ := (measurable_of_finite _).aemeasurable
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    change Tendsto (fun h : ℕ => charFun ((uniform (p^h)).map
      (fun j => normalized p h (F (j.val+1)))) t) atTop
      (𝓝 (charFun ((gaussianReal 0 1).map id) t))
    rw [Measure.map_id]
    have he (h : ℕ) : charFun ((uniform (p^h)).map
        (fun j => normalized p h (F (j.val+1)))) t =
        fourier (p^h) (fun j => normalized p h (F (j+1))) t :=
      char_uniform (p^h) (fun j => normalized p h (F (j+1))) t
    simp_rw [he]
    simpa [charFun_gaussianReal, neg_div] using arithmetic_char_limit hp hp3 hF t

#print axioms arithmetic_char_limit
#print axioms arithmetic_clt

end GrossCrossings.Directional.LensCluster46
