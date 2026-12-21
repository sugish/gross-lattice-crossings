import Main
import Lib.Analytic.DirichletTheta.MellinTheta

/-!
# Positive real part of the Mellin kernel and nonvanishing on the real axis

The kernel can be complex valued. A positive real part on the positive
axis already suffices. The identity for the Dirichlet series is needed
only where the real part of the argument exceeds one.
-/

open Complex Filter MeasureTheory Set

namespace MellinPositive

variable {f : ℝ → ℂ} {D σ : ℝ} {G : ℂ → ℂ}

/-- At a positive real exponent, the Mellin integral has positive real part.
The real Gamma integrand bounds the norm after multiplication by D. -/
theorem mellin_re_pos (hf : AEStronglyMeasurable f)
    (hb : ∀ {t : ℝ}, 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hpos : ∀ t : ℝ, 0 < t → 0 < (f t).re) (hs : 0 < σ) :
    0 < (mellin f (σ : ℂ)).re := by
  let F (t : ℝ) : ℂ := ((t ^ (σ-1) : ℝ) : ℂ) * f t
  have eq : mellin f (σ : ℂ) = ∫ t in Ioi (0 : ℝ), F t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [F, smul_eq_mul, ofReal_cpow (le_of_lt ht), ofReal_sub, ofReal_one]
  have hi : Integrable F (volume.restrict (Ioi 0)) := by
    have hm : Measurable (fun t : ℝ => ((t ^ (σ-1) : ℝ) : ℂ)) := by fun_prop
    have hi' : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (σ-1))
        (volume.restrict (Ioi 0)) := Real.GammaIntegral_convergent hs
    refine (hi'.const_mul D).mono' (hm.aestronglyMeasurable.mul hf.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 ≤ t ^ (σ-1) := Real.rpow_nonneg (le_of_lt ht) _
    change ‖((t ^ (σ-1) : ℝ) : ℂ) * f t‖ ≤ D * (Real.exp (-t) * t ^ (σ-1))
    rw [norm_mul, Complex.norm_of_nonneg hp, ← mul_assoc, mul_comm (D * _)]
    exact mul_le_mul_of_nonneg_left (hb ht) hp
  have hp : ∀ t : ℝ, 0 < t → 0 < RCLike.re (F t) := by
    intro t ht
    change 0 < (F t).re
    simp only [F, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (hpos t ht)
  rw [eq]
  change 0 < RCLike.re (∫ t in Ioi (0 : ℝ), F t)
  rw [← integral_re hi]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => RCLike.re (F t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hi.re).mpr ?_
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t => RCLike.re (F t)) ∩ Ioi 0 :=
    fun t ht => ⟨(hp t ht).ne', ht⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)

theorem mellin_ne_zero (hf : AEStronglyMeasurable f)
    (hb : ∀ {t : ℝ}, 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hpos : ∀ t : ℝ, 0 < t → 0 < (f t).re) (hs : 0 < σ) :
    mellin f (σ : ℂ) ≠ 0 :=
  ne_zero_of_re_pos (mellin_re_pos hf hb hpos hs)

/-- The identity on the smaller half-plane extends to all of Re(s) > 0. -/
theorem continue_formula (hf : AEStronglyMeasurable f)
    (hb : ∀ {t : ℝ}, 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hG : DifferentiableOn ℂ G {s : ℂ | 0 < s.re})
    (he : ∀ s : ℂ, 1 < s.re → mellin f s = Complex.Gamma s * G s)
    {s : ℂ} (hs : 0 < s.re) :
    mellin f s = Complex.Gamma s * G s := by
  have hΓ : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine Complex.differentiableAt_Gamma z ?_
    intro m h
    change 0 < z.re at hz
    rw [h, neg_re, natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have left := (mellin_differentiableOn_and_bounded hb hf).1.analyticOnNhd (isOpen_re_gt 0)
  have right := (hΓ.mul hG).analyticOnNhd (isOpen_re_gt 0)
  refine left.eqOn_of_preconnected_of_eventuallyEq right
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : 0 < re 2) ?_ hs
  filter_upwards [(isOpen_re_gt 1).mem_nhds (by simp : 1 < re 2)] with z hz
  exact he z hz

/-- Nonvanishing at every positive real argument. -/
theorem G_ne_zero (hf : AEStronglyMeasurable f)
    (hb : ∀ {t : ℝ}, 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hpos : ∀ t : ℝ, 0 < t → 0 < (f t).re)
    (hG : DifferentiableOn ℂ G {s : ℂ | 0 < s.re})
    (he : ∀ s : ℂ, 1 < s.re → mellin f s = Complex.Gamma s * G s)
    (hs : 0 < σ) :
    G (σ : ℂ) ≠ 0 := by
  intro h
  apply mellin_ne_zero hf hb hpos hs
  rw [continue_formula hf hb hG he (s := (σ : ℂ)) hs, h, mul_zero]

#print axioms mellin_re_pos
#print axioms mellin_ne_zero
#print axioms continue_formula
#print axioms G_ne_zero

end MellinPositive
