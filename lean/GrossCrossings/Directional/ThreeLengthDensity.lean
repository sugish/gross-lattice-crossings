import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


/-!
# The comparison measure for the two lengths

The measure has density s³t on the closed region 0 ≤ s ≤ t. The lower
rectangle is evaluated by disintegrating over the first coordinate.
-/

namespace GrossCrossings.Directional.ThreeLengthDensity

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def density : Measure (ℝ × ℝ) :=
  (volume.restrict {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2}).withDensity
    (fun p => ENNReal.ofReal (p.1 ^ 3 * p.2))

theorem density_ae : ∀ᵐ p ∂density, 0 ≤ p.1 ∧ p.1 ≤ p.2 := by
  unfold density
  apply withDensity_absolutelyContinuous
  exact ae_restrict_mem ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd))

/-- Evaluate a measurable region from its vertical sections inside the
support cone. No regularity of the bounding functions is required beyond
the measurable region, the displayed bounds and the section identity. -/
theorem density_graph {S : Set (ℝ × ℝ)} {a b B : ℝ} {L U : ℝ → ℝ}
    (hS : MeasurableSet S) (hab : a ≤ b)
    (hLU : ∀ s ∈ Icc a b, L s ≤ U s) (hB : ∀ s ∈ Icc a b, U s ≤ B)
    (hgraph : ∀ s t : ℝ, (s, t) ∈ S ∧ (0 ≤ s ∧ s ≤ t) ↔
      s ∈ Icc a b ∧ t ∈ Icc (L s) (U s)) :
    density S = ENNReal.ofReal (∫ s in a..b, s ^ 3 * ∫ t in (L s)..(U s), t) := by
  classical
  let R := S ∩ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2}
  let f := fun p : ℝ × ℝ => p.1 ^ 3 * p.2
  have hR : MeasurableSet R := hS.inter ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd))
  have hf : IntegrableOn f R volume := by
    have hcont : Continuous f := (continuous_fst.pow 3).mul continuous_snd
    refine (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) (μ := volume) (K := Icc a b ×ˢ Icc 0 B)).mono_set ?_
    rintro ⟨s, t⟩ h
    have ht := (hgraph s t).mp h
    exact ⟨ht.1, h.2.1.trans h.2.2, ht.2.2.trans (hB s ht.1)⟩
  have hn : 0 ≤ᵐ[volume.restrict R] f := by
    filter_upwards [ae_restrict_mem hR] with p hp
    exact mul_nonneg (pow_nonneg hp.2.1 _) (hp.2.1.trans hp.2.2)
  have hi : Integrable (R.indicator f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hf.integrable_indicator hR
  let g := fun s : ℝ => ∫ t in Icc (L s) (U s), s ^ 3 * t
  have hsec (s : ℝ) :
      (∫ t : ℝ, R.indicator f (s, t)) = (Icc a b).indicator g s := by
    have hm (t : ℝ) : (s, t) ∈ R ↔ s ∈ Icc a b ∧ t ∈ Icc (L s) (U s) := hgraph s t
    by_cases h : s ∈ Icc a b
    · rw [indicator_of_mem h]
      unfold g
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with t
      simp only [indicator_apply, hm, h, true_and, f]
    · simp [hm, h]
  rw [density, withDensity_apply _ hS, Measure.restrict_restrict hS]
  change (∫⁻ p in R, ENNReal.ofReal (f p)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn, ← integral_indicator hR,
    Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [hsec]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only [g]
  rw [intervalIntegral.integral_of_le (hLU s hs), ← integral_Icc_eq_integral_Ioc,
    integral_const_mul]

/-- The lower rectangle cut out by a pair of length bounds. The diagonal
and both coordinate boundaries are included, even when a = 0 or a = b. -/
theorem density_Iic {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    density (Iic (a, b)) = ENNReal.ofReal (∫ s in 0..a, s ^ 3 * ∫ t in s..b, t) := by
  refine density_graph (L := id) (U := fun _ => b) (B := b) measurableSet_Iic ha
    (fun _ hs => hs.2.trans hab) (fun _ _ => le_rfl) ?_
  intro s t
  change (s ≤ a ∧ t ≤ b) ∧ (0 ≤ s ∧ s ≤ t) ↔ (0 ≤ s ∧ s ≤ a) ∧ s ≤ t ∧ t ≤ b
  exact ⟨fun h => ⟨⟨h.2.1, h.1.1⟩, h.2.2, h.1.2⟩,
    fun h => ⟨⟨h.1.2, h.2.2⟩, h.1.1, h.2.1⟩⟩

theorem density_Iic_ne_top {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    density (Iic (a, b)) ≠ ∞ := by
  rw [density_Iic ha hab]
  exact ENNReal.ofReal_ne_top

end

end GrossCrossings.Directional.ThreeLengthDensity
