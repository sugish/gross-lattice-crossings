import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Periodizing one compactly supported smooth test

The kernel in Section 2 of short-partners-v21.md has argument
(x − n) / s and positive scale s. We prove its absolutely convergent
Fourier expansion and remove the zero term. No positivity, support
location or quantitative support bound on the real test is required.
-/

namespace GrossCrossings.Directional.PartnerPoisson

open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

variable {s : ℝ}

/-- Scaling in the Fourier convention with negative sign. -/
theorem dilation (f : ℝ → ℂ) (hs : 0 < s) (t : ℝ) :
    𝓕 (fun x : ℝ => f (x / s)) t = (s : ℂ) * 𝓕 f (s * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_div
    (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * (s * t)) * Complex.I) • f y) s
  rw [abs_of_pos hs, Complex.real_smul] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [] with x
  have he : -2 * Real.pi * (x / s) * (s * t) = -2 * Real.pi * x * t := by
    field_simp
  rw [he]

/-- The Schwartz version of Poisson summation as a HasSum statement. -/
theorem schwartz_series (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasSum (fun n : ℤ => 𝓕 (f : ℝ → ℂ) n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n * x))
      (∑' n : ℤ, f (x + n)) := by
  have h : Summable (fun n : ℤ => (𝓕 f) (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hm : Summable (fun n : ℤ => (𝓕 f) (n : ℝ) * fourier n (x : UnitAddCircle)) := by
    apply Summable.of_norm
    refine h.norm.congr ?_
    intro n
    have hn : ‖fourier n (x : UnitAddCircle)‖ = 1 :=
      (AddCircle.toCircle (n • (x : UnitAddCircle))).norm_coe
    rw [norm_mul, hn, mul_one]
  rw [SchwartzMap.tsum_eq_tsum_fourier]
  refine hm.hasSum.congr_fun ?_
  intro n
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← SchwartzMap.fourier_coe]

/-- The actual dilation of a compactly supported real test. -/
theorem periodization {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : 0 < s) (x : ℝ) :
    HasSum (fun t : ℤ => (s : ℂ) * 𝓕 (fun z : ℝ => (ψ z : ℂ)) (s * t) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t * x))
      (↑(∑' n : ℤ, ψ ((x - n) / s)) : ℂ) := by
  let g : ℝ → ℂ := fun y => (ψ (y / s) : ℂ)
  have hg : HasCompactSupport g := by
    have k := (hc.comp_left Complex.ofReal_zero).comp_homeomorph
      (Homeomorph.mulRight₀ s⁻¹ (inv_ne_zero hs.ne'))
    simpa only [g, div_eq_mul_inv, Function.comp_def, Homeomorph.coe_mulRight₀] using k
  have hd : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (hψ.comp (contDiff_id.div_const s))
  let f := hg.toSchwartzMap hd
  have h := schwartz_series f x
  have he : (∑' n : ℤ, f (x + n)) = (↑(∑' n : ℤ, ψ ((x - n) / s)) : ℂ) := by
    rw [Complex.ofReal_tsum, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => f (x + n))]
    simp only [Equiv.neg_apply, Int.cast_neg, sub_eq_add_neg]
    rfl
  rw [he] at h
  refine h.congr_fun ?_
  intro n
  rw [← dilation (fun z : ℝ => (ψ z : ℂ)) hs]
  rfl

/-- On the physical side of the identity only finitely many integers contribute. -/
theorem physical_finite {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hs : 0 < s) (x : ℝ) :
    Function.HasFiniteSupport (fun n : ℤ => ψ ((x - n) / s)) := by
  have h : HasCompactSupport (fun y : ℝ => ψ ((x - y) / s)) := by
    have k := (hc.comp_homeomorph (Homeomorph.mulRight₀ s⁻¹ (inv_ne_zero hs.ne'))).comp_homeomorph
      (Homeomorph.subLeft x)
    simpa only [div_eq_mul_inv, Function.comp_def, Homeomorph.coe_mulRight₀,
      Homeomorph.coe_subLeft] using k
  have he : ∀ᶠ n : ℤ in Filter.cofinite, ψ ((x - n) / s) = 0 :=
    Filter.Eventually.mono (Int.tendsto_coe_cofinite h.isCompact.compl_mem_cocompact)
      (fun _ hn => image_eq_zero_of_notMem_tsupport (f := fun y : ℝ => ψ ((x - y) / s)) hn)
  exact Filter.mem_cofinite.mp he

/-- The term t = 0 before restricting to a residue grid. -/
theorem constant_term (ψ : ℝ → ℝ) :
    𝓕 (fun z : ℝ => (ψ z : ℂ)) (0 : ℝ) = (↑(∫ z, ψ z) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
  simp

/-- Centering removes only t = 0, including when x is rational. -/
theorem centered {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : 0 < s) (x : ℝ) :
    HasSum (fun t : ℤ => if t = 0 then 0 else
      (s : ℂ) * 𝓕 (fun z : ℝ => (ψ z : ℂ)) (s * t) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t * x))
      ((↑(∑' n : ℤ, ψ ((x - n) / s)) : ℂ) - (s : ℂ) * ↑(∫ z, ψ z)) := by
  refine ((periodization hc hψ hs x).sub
    (hasSum_ite_eq (0 : ℤ) ((s : ℂ) * ↑(∫ z, ψ z)))).congr_fun ?_
  intro t
  by_cases ht : t = 0
  · subst t
    simp [constant_term]
  · simp [ht]

end GrossCrossings.Directional.PartnerPoisson
