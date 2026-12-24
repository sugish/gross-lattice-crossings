import GrossCrossings.Directional.ThreeShortLines
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rank probabilities from the two shortest-length CDFs

The rank is the dimension spanned by vectors in the closed radius-t ball.
The hypotheses identify its two tail probabilities with the primitive-frame
integrals. Rank at most two is required only almost surely, to allow t = 1.
Z represents zeta(3).
-/

namespace GrossCrossings.Directional.ThreeShortCdf

open MeasureTheory Real ThreeShortLines

noncomputable section

def first (Z t : ℝ) : ℝ := (2 * π * t ^ 3 / 3 - 11 * t ^ 6 / 12) / Z

def second (Z t : ℝ) : ℝ := t ^ 6 / (2 * Z)

def oneLine (Z t : ℝ) : ℝ := (2 * π * t ^ 3 / 3 - 17 * t ^ 6 / 12) / Z

theorem mass_sum (Z t : ℝ) :
    (1 - first Z t) + oneLine Z t + second Z t = 1 := by
  unfold first oneLine second
  ring

/-- Obtain all three probabilities, with the coefficient 17/12 for rank one. -/
theorem rank_law {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → ℕ) (hr : Measurable r) (hrank : ∀ᵐ x ∂μ, r x ≤ 2)
    {t Z : ℝ}
    (h₁ : μ.real {x | 1 ≤ r x} = lines t Z - flags t Z + planes t Z)
    (h₂ : μ.real {x | 2 ≤ r x} = t ^ 6 / (2 * Z)) :
    μ.real {x | r x = 0} = 1 - first Z t ∧
    μ.real {x | r x = 1} = oneLine Z t ∧
    μ.real {x | r x = 2} = second Z t := by
  have hA : MeasurableSet {x | 1 ≤ r x} := measurableSet_le measurable_const hr
  have hB : MeasurableSet {x | 2 ≤ r x} := measurableSet_le measurable_const hr
  have hsub : {x | 2 ≤ r x} ⊆ {x | 1 ≤ r x} :=
    fun _ hx => le_trans (by decide : (1 : ℕ) ≤ 2) hx
  rw [cumulative] at h₁
  refine ⟨?_, ?_, ?_⟩
  · have e : {x | r x = 0} = {x | 1 ≤ r x}ᶜ := by
      ext x
      change r x = 0 ↔ ¬ 1 ≤ r x
      omega
    rw [e, measureReal_compl hA, probReal_univ, h₁, first]
  · have e : {x | r x = 1} = {x | 1 ≤ r x} \ {x | 2 ≤ r x} := by
      ext x
      change r x = 1 ↔ 1 ≤ r x ∧ ¬ 2 ≤ r x
      omega
    rw [e, measureReal_sdiff hsub hB, h₁, h₂, oneLine]
    ring
  · have e : {x | r x = 2} =ᵐ[μ] {x | 2 ≤ r x} := by
      filter_upwards [hrank] with x hx
      change (r x = 2) = (2 ≤ r x)
      apply propext
      omega
    simpa only [Measure.real, measure_congr e, second] using h₂

theorem first_strict {Z : ℝ} (hZ : 0 < Z) : StrictMonoOn (first Z) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have h : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.1 (by decide)
  have hu : b ^ 3 ≤ (1 : ℝ) := by
    simpa using pow_le_pow_left₀ hb.1 hb.2 3
  have hpos : 0 < 2 * π / 3 - 11 * (b ^ 3 + a ^ 3) / 12 := by
    linarith [Real.pi_gt_three]
  unfold first
  exact (div_lt_div_iff_of_pos_right hZ).mpr (by
    nlinarith only [mul_pos (sub_pos.mpr h) hpos])

theorem second_strict {Z : ℝ} (hZ : 0 < Z) : StrictMonoOn (second Z) (Set.Icc 0 1) := by
  intro a ha b _ hab
  exact (div_lt_div_iff_of_pos_right (show 0 < 2 * Z by positivity)).mpr
    (pow_lt_pow_left₀ hab ha.1 (by decide))

theorem oneLine_pos {Z t : ℝ} (hZ : 0 < Z) (ht : 0 < t) (hu : t ≤ 1) :
    0 < oneLine Z t := by
  have h : t ^ 3 ≤ (1 : ℝ) := by
    simpa using pow_le_pow_left₀ ht.le hu 3
  have hpos : 0 < 2 * π / 3 - 17 * t ^ 3 / 12 := by linarith [Real.pi_gt_three]
  unfold oneLine
  exact div_pos (by nlinarith only [mul_pos (pow_pos ht 3) hpos]) hZ

/-- The only numerical check needed for positivity of the empty event is
the value of the first CDF at the right endpoint. -/
theorem masses_pos {Z t : ℝ} (hZ : 0 < Z) (hcap : 2 * π / 3 - 11 / 12 < Z)
    (ht : 0 < t) (hu : t ≤ 1) :
    0 < 1 - first Z t ∧ 0 < oneLine Z t ∧ 0 < second Z t := by
  have htop : first Z 1 < 1 := by
    unfold first
    rw [div_lt_one hZ]
    simpa using hcap
  have hle : first Z t ≤ first Z 1 :=
    (first_strict hZ).monotoneOn ⟨ht.le, hu⟩ ⟨zero_le_one, le_rfl⟩ hu
  exact ⟨sub_pos.mpr (hle.trans_lt htop), oneLine_pos hZ ht hu,
    div_pos (pow_pos ht 6) (by positivity)⟩

end

end GrossCrossings.Directional.ThreeShortCdf
