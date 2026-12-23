import GrossCrossings.Directional.SignFiberDiskSum
import GrossCrossings.Directional.SignFiberDyadicOverlapIntegral
import GrossCrossings.Directional.SignFiberDyadicBand

/-!
# Summing row estimates without losing a multiplicity

The error for the union is integrated only once. The error per row
is multiplied by the number of external orientations.
-/

namespace GrossCrossings.Directional.SignFiberGateSum

open Real MeasureTheory Finset
noncomputable section

def I (u : ℝ) (f : ℝ → ℝ) := ∫ s in (0:ℝ)..u*4, 6*s/π*f s

theorem integrable {f : ℝ → ℝ} (u : ℝ) (hf : Measurable f) (hb : ∀ s, |f s| ≤ 1) :
    IntervalIntegrable (fun s => 6*s/π*f s) volume 0 (u*4) := by
  have hc : Continuous (fun s : ℝ => 6*s/π) := by fun_prop
  have h := hc.intervalIntegrable 0 (u*4) (μ := volume)
  rw [intervalIntegrable_iff] at h ⊢
  unfold IntegrableOn at h ⊢
  refine h.norm.mono' (hc.measurable.mul hf).aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_mul,Real.norm_eq_abs (f s)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb s)

theorem mean_bound {α : Type*} [Fintype α] (f : α → ℝ)
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, f i) / Fintype.card α ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) (by positivity), ?_⟩
  refine le_trans ?_ (div_self_le_one (Fintype.card α : ℝ))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa using sum_le_sum (s := univ) (fun i _ => (h i).2)

theorem combine {α : Type*} (S : Finset α) (f : α → ℝ → ℝ) (p : ℝ → ℝ)
    {u C main e : ℝ} (hu : 0 < u)
    (hf : ∀ i ∈ S, Measurable (f i)) (hb : ∀ i ∈ S, ∀ s, |f i s| ≤ 1)
    (hp : Measurable p) (hp' : ∀ s, |p s| ≤ 1)
    (hc : I u (fun s => |p s - ∑ i ∈ S, f i s|) ≤ C)
    (he : ∀ i ∈ S, |I u (f i) - main| ≤ e) :
    |I u p - S.card * main| ≤ C + S.card * e := by
  have hF : ∀ i ∈ S,
      IntervalIntegrable (fun s => 6*s/π*f i s) volume 0 (u*4) :=
    fun i hi => integrable u (hf i hi) (hb i hi)
  have hL : |I u p - ∑ i ∈ S, I u (f i)| ≤ C := by
    apply le_trans _ hc
    unfold I
    have hs : IntervalIntegrable (fun s => ∑ i ∈ S, 6*s/π*f i s) volume 0 (u*4) := by
      have hh : (fun s => ∑ i ∈ S, 6*s/π*f i s) = (∑ i ∈ S, fun s => 6*s/π*f i s) := by
        funext s
        simp only [Finset.sum_apply]
      rw [hh]
      exact IntervalIntegrable.sum S hF
    rw [← intervalIntegral.integral_finsetSum hF,
      ← intervalIntegral.integral_sub (integrable u hp hp') hs]
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    apply le_of_eq
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    have h0 : 0 < s := hs.1
    simp only [← mul_sum, ← mul_sub, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 6*s/π by positivity)]
  have hR : |(∑ i ∈ S, I u (f i)) - S.card * main| ≤ S.card * e := by
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul] using
      (abs_sum_le_sum_abs (fun i => I u (f i) - main) S).trans (sum_le_sum he)
  exact (abs_sub_le _ _ _).trans (add_le_add hL hR)

theorem mixture {α : Type*} (S : Finset α) (a p : α → ℝ) {b c e : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∑ i ∈ S, a i = b)
    (h : ∀ i ∈ S, |p i - c| ≤ e) :
    |(∑ i ∈ S, a i * p i) - b*c| ≤ b*e := by
  rw [← hb, sum_mul, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha i hi)]
  exact mul_le_mul_of_nonneg_left (h i hi) (ha i hi)

end
end GrossCrossings.Directional.SignFiberGateSum
