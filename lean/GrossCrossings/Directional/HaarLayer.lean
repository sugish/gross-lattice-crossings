import GrossCrossings.Directional.HaarChart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# One determinant weight on the positive unit cone

Layering the determinant at height t leaves the sector t < D ≤ 1. Its
angular measure is (1 − t^n)/n times the surface measure. Integrating
this factor gives 1/(n+1). All angular tests are nonnegative, including
unbounded tests of infinite mass.
-/

namespace GrossCrossings.Directional.HaarLayer

open MeasureTheory HaarCone HaarGroup Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- Integration of the sector factor over the possible positive heights. -/
theorem height (hn : 0 < n) :
    ((n : ℝ≥0∞) + 1) * (∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((1 - t ^ n) / (n : ℝ))) = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : Continuous (fun t : ℝ => (1 - t ^ n) / (n : ℝ)) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => (1 - t ^ n) / (n : ℝ)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hc.intervalIntegrable (0 : ℝ) 1)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun t => (1 - t ^ n) / (n : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2)) hp.le
  have hreal : ((n : ℝ) + 1) * (∫ t in Ioc (0 : ℝ) 1,
      (1 - t ^ n) / (n : ℝ)) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        ((show Continuous (fun t : ℝ => t ^ n) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    simp only [sub_zero, one_smul, one_pow, zero_pow (Nat.succ_ne_zero n)]
    field_simp
    ring
  have hcast : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add hp.le zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← hcast,
    ← ENNReal.ofReal_mul (by positivity), hreal, ENNReal.ofReal_one]

/-- Angular law left by a cut at a single height. -/
theorem angular (hn : 0 < n) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (volume.restrict {B : Frame n | t < D (axes n) B ∧ D (axes n) B ≤ 1}).map
      (normal (axes n)) =
      ENNReal.ofReal ((1 - t ^ n) / (n : ℝ)) • surface (axes n) := by
  ext S hS
  rw [Measure.map_apply (measurable_normal _) hS,
    Measure.restrict_apply (hS.preimage (measurable_normal _)), Measure.smul_apply, smul_eq_mul]
  have he : normal (axes n) ⁻¹' S ∩ {B | t < D (axes n) B ∧ D (axes n) B ≤ 1} =
      sector (axes n) t 1 S := by
    ext B
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, sector]
    tauto
  rw [he, volume_sector (axes n) hn ht.1.le ht.2 hS, one_pow]

variable {f : Frame n → ℝ≥0∞}

private def layers (f : Frame n → ℝ≥0∞) (B : Frame n) (t : ℝ) :=
  if t < D (axes n) B then f (normal (axes n) B) else 0

private theorem column {B : Frame n} (hB : 0 < D (axes n) B ∧ D (axes n) B ≤ 1) :
    (∫⁻ t in Ioc (0 : ℝ) 1, layers f B t) =
      ENNReal.ofReal (D (axes n) B) * f (normal (axes n) B) := by
  have he : layers f B =
      (Iio (D (axes n) B)).indicator (fun _ => f (normal (axes n) B)) := by
    funext t
    simp [layers, Set.indicator]
  have hcap : Iio (D (axes n) B) ∩ Ioc 0 1 = Ioo 0 (D (axes n) B) := by
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hB.2⟩⟩
  rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    hcap, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]

private theorem row (hn : 0 < n) (hf : Measurable f) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ B in {B | 0 < D (axes n) B ∧ D (axes n) B ≤ 1}, layers f B t) =
      ENNReal.ofReal ((1 - t ^ n) / (n : ℝ)) * ∫⁻ B, f B ∂surface (axes n) := by
  have hs : MeasurableSet {B | t < D (axes n) B} :=
    measurableSet_lt measurable_const (continuous_D _).measurable
  have he : (fun B => layers f B t) =
      {B | t < D (axes n) B}.indicator (fun B => f (normal (axes n) B)) := by
    funext B
    simp [layers, Set.indicator]
  have hcap : {B | t < D (axes n) B} ∩ {B | 0 < D (axes n) B ∧ D (axes n) B ≤ 1} =
      {B | t < D (axes n) B ∧ D (axes n) B ≤ 1} := by
    ext B
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.1.trans h.1, h.2⟩⟩
  rw [he, lintegral_indicator hs, Measure.restrict_restrict hs, hcap,
    ← lintegral_map hf (measurable_normal _), angular hn ht, lintegral_smul_measure, smul_eq_mul]

/-- The weighted cone formula for every nonnegative measurable angular test. -/
theorem layer (hn : 0 < n) (hf : Measurable f) :
    ((n : ℝ≥0∞) + 1) * (∫⁻ B in {B | 0 < D (axes n) B ∧ D (axes n) B ≤ 1},
      ENNReal.ofReal (D (axes n) B) * f (normal (axes n) B)) =
      ∫⁻ B, f B ∂surface (axes n) := by
  have hs : MeasurableSet {B | 0 < D (axes n) B ∧ D (axes n) B ≤ 1} :=
    (continuous_D _).measurable measurableSet_Ioc
  have hm : Measurable (Function.uncurry (layers f)) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_snd ((continuous_D _).measurable.comp measurable_fst)
    · exact hf.comp ((measurable_normal _).comp measurable_fst)
    · exact measurable_const
  have hc : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t ^ n) / (n : ℝ))) := by
    fun_prop
  calc
    _ = ((n : ℝ≥0∞) + 1) * ∫⁻ B in {B | 0 < D (axes n) B ∧ D (axes n) B ≤ 1},
        ∫⁻ t in Ioc (0 : ℝ) 1, layers f B t := by
      exact congrArg _ (setLIntegral_congr_fun hs fun _ hB => (column hB).symm)
    _ = ((n : ℝ≥0∞) + 1) * ∫⁻ t in Ioc (0 : ℝ) 1,
        ∫⁻ B in {B | 0 < D (axes n) B ∧ D (axes n) B ≤ 1}, layers f B t := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = ((n : ℝ≥0∞) + 1) * ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 - t ^ n) / (n : ℝ)) * ∫⁻ B, f B ∂surface (axes n) := by
      exact congrArg _ (setLIntegral_congr_fun measurableSet_Ioc fun _ ht => row hn hf ht)
    _ = _ := by rw [lintegral_mul_const _ hc, ← mul_assoc, height hn, one_mul]

end

end GrossCrossings.Directional.HaarLayer
