import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sections of the Euclidean product ball

For the orthogonal decomposition into two blocks, the ambient squared
norm is the sum of the two squared norms. The product type itself has the
sup norm, so we specify the set by an inequality. No orthonormal basis
or choice of Haar scale is needed for the slicing identity.
-/

namespace GrossCrossings.Directional.WindowDensitySlice

open MeasureTheory Metric Set Module
noncomputable section

variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]

def block : Set (E × F) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}

def closedBlock : Set (E × F) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1}

variable {E F}

theorem block_fiber (x : E) :
    Prod.mk x ⁻¹' block E F = ball (0 : F) (Real.sqrt (1 - ‖x‖ ^ 2)) := by
  ext y
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1 ↔ _
  rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> linarith

theorem closedBlock_fiber {x : E} (hx : ‖x‖ ≤ 1) :
    Prod.mk x ⁻¹' closedBlock E F = closedBall (0 : F) (Real.sqrt (1 - ‖x‖ ^ 2)) := by
  ext y
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 ↔ _
  have ht : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) ht]
  constructor <;> intro h <;> linarith

theorem closedBlock_subset :
    closedBlock E F ⊆ closedBall (0 : E × F) 1 := by
  intro p hp
  change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 at hp
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

private theorem sqrt_pow {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (Real.sqrt t) ^ k = t ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht, show 1 / 2 * (k : ℝ) = k / 2 by ring]

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (ν : Measure F) [ν.IsAddHaarMeasure]

theorem open_section (x : E) :
    ν.real (Prod.mk x ⁻¹' block E F) =
      if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ ((finrank ℝ F : ℝ) / 2) * ν.real (ball 0 1)
      else 0 := by
  rw [block_fiber]
  split_ifs with hx
  · have ht : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [measureReal_def, ν.addHaar_ball_of_pos _ (Real.sqrt_pos.mpr ht), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), sqrt_pow ht.le, measureReal_def]
  · have ht : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
    simp [Real.sqrt_eq_zero_of_nonpos ht]

theorem closed_section (x : E) :
    ν.real (Prod.mk x ⁻¹' closedBlock E F) =
      if ‖x‖ ≤ 1 then (1 - ‖x‖ ^ 2) ^ ((finrank ℝ F : ℝ) / 2) * ν.real (ball 0 1)
      else 0 := by
  split_ifs with hx
  · have ht : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [closedBlock_fiber hx, ν.addHaar_real_closedBall _ (Real.sqrt_nonneg _), sqrt_pow ht]
  · have hempty : Prod.mk x ⁻¹' closedBlock E F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 at hy
      nlinarith [sq_nonneg ‖y‖]
    simp [hempty]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace F] [BorelSpace E] in
theorem integral_sections {S : Set (E × F)} (hS : MeasurableSet S)
    (f : E → ℝ) (hf : IntegrableOn (fun p : E × F => f p.1) S (μ.prod ν)) :
    ∫ p in S, f p.1 ∂μ.prod ν = ∫ x, ν.real (Prod.mk x ⁻¹' S) * f x ∂μ := by
  rw [← integral_indicator hS, integral_prod _ (hf.integrable_indicator hS)]
  apply integral_congr_ae
  filter_upwards with x
  have hs : MeasurableSet (Prod.mk x ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
  change ∫ y, (Prod.mk x ⁻¹' S).indicator (fun _ => f x) y ∂ν = _
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

theorem block_integrable {S : Set (E × F)} (hs : S ⊆ closedBlock E F)
    (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun p : E × F => g (‖p.1‖ ^ 2)) S (μ.prod ν) := by
  have hc : Continuous (fun p : E × F => g (‖p.1‖ ^ 2)) := hg.comp (continuous_fst.norm.pow 2)
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E × F) 1)).mono_set
    (hs.trans closedBlock_subset)

theorem open_integral (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ p in block E F, g (‖p.1‖ ^ 2) ∂μ.prod ν =
      ν.real (ball 0 1) * ∫ x, (if ‖x‖ < 1 then
        (1 - ‖x‖ ^ 2) ^ ((finrank ℝ F : ℝ) / 2) * g (‖x‖ ^ 2) else 0) ∂μ := by
  have hs : MeasurableSet (block E F) :=
    (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))
      continuous_const).measurableSet
  have hsub : block E F ⊆ closedBlock E F := by
    intro p hp
    change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 at hp
    exact hp.le
  rw [integral_sections ν μ hs (fun x => g (‖x‖ ^ 2)) (block_integrable ν μ hsub g hg),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [open_section]
  split_ifs <;> ring

theorem closed_integral (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ p in closedBlock E F, g (‖p.1‖ ^ 2) ∂μ.prod ν =
      ν.real (ball 0 1) * ∫ x, (if ‖x‖ ≤ 1 then
        (1 - ‖x‖ ^ 2) ^ ((finrank ℝ F : ℝ) / 2) * g (‖x‖ ^ 2) else 0) ∂μ := by
  have hs : MeasurableSet (closedBlock E F) :=
    (isClosed_le ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))
      continuous_const).measurableSet
  rw [integral_sections ν μ hs (fun x => g (‖x‖ ^ 2)) (block_integrable ν μ Subset.rfl g hg),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [closed_section]
  split_ifs <;> ring

end
end GrossCrossings.Directional.WindowDensitySlice
