import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Positive logarithmic intervals

We first identify the mass as an extended nonnegative real. In particular
it is finite before passing to the real-valued integral. The density is only
required to be continuous and nonnegative on the positive ray.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GrossCrossings.Directional.HaarInterval

variable {μ : Measure ℝ} {g : ℝ → ℝ} {a b A c d : ℝ}

/-- The compact interval stays away from the possible singularity at zero. -/
theorem mass
    (hμ : μ = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (g t)))
    (hg : ContinuousOn g (Ioi 0)) (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    (ha : 0 < a) (hab : a < b) :
    μ (Ico a b) = ENNReal.ofReal (∫ t in a..b, g t) := by
  have hsub : Ico a b ⊆ Ioi (0 : ℝ) := fun _ ht => ha.trans_le ht.1
  have hint : IntegrableOn g (Ico a b) :=
    (hg.mono (show Icc a b ⊆ Ioi (0 : ℝ) from fun _ ht => ha.trans_le ht.1)).integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ico a b)] g :=
    ae_restrict_of_forall_mem measurableSet_Ico fun t ht => hpos t (hsub ht)
  rw [hμ, withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_self_of_subset_left hsub, intervalIntegral.integral_of_le hab.le,
    ← integral_Ico_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- The half-open interval has the same integral as the usual oriented interval. -/
theorem interval
    (hμ : μ = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (g t)))
    (hg : ContinuousOn g (Ioi 0)) (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    (ha : 0 < a) (hab : a < b) :
    μ.real (Ico a b) = ∫ t in a..b, g t := by
  rw [measureReal_def, mass hμ hg hpos ha hab]
  exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab.le
    fun t ht => hpos t (ha.trans_le ht.1))

/-- The logarithmic coordinate corresponding to a positive value below the cap. -/
noncomputable def J (A y : ℝ) : ℝ := -2 * Real.log (y / A)

theorem J_bounds (hA : 1 < A) (hc : 0 < c) (hcd : c < d) (hd : d < A) :
    0 < J A d ∧ J A d < J A c := by
  have hA₀ := zero_lt_one.trans hA
  have hlog := Real.log_neg (div_pos (hc.trans hcd) hA₀) ((div_lt_one hA₀).mpr hd)
  have hlt := Real.log_lt_log (div_pos hc hA₀) (div_lt_div_of_pos_right hcd hA₀)
  unfold J
  constructor <;> linarith

/-- Larger original values give smaller logarithmic coordinates. -/
theorem transformed
    (hμ : μ = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (g t)))
    (hg : ContinuousOn g (Ioi 0)) (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    (hA : 1 < A) (hc : 0 < c) (hcd : c < d) (hd : d < A) :
    μ.real (Ico (J A d) (J A c)) = ∫ t in J A d..J A c, g t := by
  obtain ⟨hl, hr⟩ := J_bounds hA hc hcd hd
  exact interval hμ hg hpos hl hr

end GrossCrossings.Directional.HaarInterval
