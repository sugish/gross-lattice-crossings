import FourierWeights

/-!
# A linear bound on the integrated square

A complex model of bounded mean square approximating a real function
up to o(1) controls its square integral from a fixed nonnegative origin.
-/
noncomputable section
namespace UniformFourier

open Set Filter MeasureTheory Topology

theorem window_of_interval {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ u : ℝ, a ≤ u → IntervalIntegrable f volume a u)
    (U L : ℝ) (hU : a ≤ U) (hL : 0 < L) : IntegrableOn f (Icc U (U+L)) := by
  have hab : a ≤ U+L := by linarith
  have hi : IntegrableOn f (Icc a (U+L)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hf (U+L) hab)
  exact hi.mono_set (fun _ hu => ⟨hU.trans hu.1, hu.2⟩)

theorem bounded_real {f : ℝ → ℝ} {P : ℝ → ℂ} {a : ℝ}
    (hf : ∀ u : ℝ, a ≤ u → IntervalIntegrable f volume a u)
    (hf2 : ∀ u : ℝ, a ≤ u → IntervalIntegrable (fun v => (f v)^2) volume a u)
    (hp : BoundedMean P a) (he : Tendsto (fun u => (f u : ℂ) - P u) atTop (𝓝 0)) :
    BoundedMean (fun u => (f u : ℂ)) a := by
  let E := fun u => (f u : ℂ) - P u
  have hE (U L : ℝ) (hU : a ≤ U) (hL : 0 < L) : IntegrableOn E (Icc U (U+L)) :=
    Integrable.sub (window_of_interval hf U L hU hL).ofReal (hp.1 U L hU hL)
  have hE2 (U L : ℝ) (hU : a ≤ U) (hL : 0 < L) :
      IntegrableOn (fun u => ‖E u‖^2) (Icc U (U+L)) := by
    refine sqdiff_integrable (window_of_interval hf U L hU hL).ofReal (hp.1 U L hU hL)
      ?_ (hp.2.1 U L hU hL)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact window_of_interval hf2 U L hU hL
  have hB : BoundedMean E a := by
    refine ⟨hE,hE2,1,one_pos,vanishing_means hE2 (fun _ => sq_nonneg _) ?_ one_pos⟩
    simpa [E] using he.norm.pow 2
  simpa only [E, sub_add_cancel] using hB.add hp

theorem linear_integral {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : BoundedMean (fun u => (f u : ℂ)) a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, (∫ v in a..u, (f v)^2) ≤ C*u := by
  obtain ⟨C,hC,hb⟩ := h.sq.bound
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun u => u-a) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right _ (-a) (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop))
  filter_upwards [ht.eventually hb, eventually_ge_atTop a] with u hu hau
  have H := hu a le_rfl
  rw [show a + (u-a) = u by ring] at H
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at H
  rw [intervalIntegral.integral_of_le hau, ← integral_Icc_eq_integral_Ioc]
  exact H.trans (mul_le_mul_of_nonneg_left (sub_le_self u ha) hC.le)

theorem mean_from_approx {f : ℝ → ℝ} {P : ℝ → ℂ}
    (hf : ∀ u : ℝ, Real.log 21 ≤ u → IntervalIntegrable f volume (Real.log 21) u)
    (hf2 : ∀ u : ℝ, Real.log 21 ≤ u →
      IntervalIntegrable (fun v => (f v)^2) volume (Real.log 21) u)
    (hp : BoundedMean P (Real.log 21))
    (he : Tendsto (fun u => (f u : ℂ) - P u) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, (∫ v in Real.log 21..u, (f v)^2) ≤ C*u :=
  linear_integral (Real.log_nonneg (by norm_num)) (bounded_real hf hf2 hp he)

#print axioms mean_from_approx
end UniformFourier
end
