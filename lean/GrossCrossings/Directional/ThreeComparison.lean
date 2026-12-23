import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# A comparison of shape integrals with a height cutoff

Section 2 of the three-dimensional transfer paper uses a compactly supported
smoothing of a truncated test. Work on the lifted space with a probability
kernel for the perturbations. Haar invariance is expressed by measure
preservation for almost every perturbation.

The external estimate for the smoothed tests and the Haar tail estimate
are inputs. The comparison uses no bound on the arithmetic cusp mass.
-/

namespace GrossCrossings.Directional.ThreeComparison

open MeasureTheory
noncomputable section

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]

/-- Truncate at height H before smoothing. -/
def cut (D : X → ℝ) (H : ℝ) (U : X → ℝ) :=
  {x | D x ≤ H}.indicator U

/-- The kernel measure already includes the nonnegative bump. -/
def smooth (π : Measure G) (act : X → G → X) (U : X → ℝ) (x : X) : ℝ :=
  ∫ h, U (act x h) ∂π

/-- The tests and their complements take values in the same interval. -/
structure Test (B : ℝ) (U : X → ℝ) : Prop where
  meas : Measurable U
  bounds : ∀ x, 0 ≤ U x ∧ U x ≤ B

variable {μ ν : Measure X} {π : Measure G} {act : X → G → X}
    {U V F D : X → ℝ} {B H ε τ : ℝ}

theorem Test.compl (hU : Test B U) : Test B (fun x => B - U x) := by
  exact ⟨measurable_const.sub hU.meas, fun x =>
    ⟨sub_nonneg.mpr (hU.bounds x).2, sub_le_self _ (hU.bounds x).1⟩⟩

theorem Test.cut (hU : Test B U) (hB : 0 ≤ B) (hD : Measurable D) (H : ℝ) :
    Test B (ThreeComparison.cut D H U) := by
  refine ⟨hU.meas.indicator (measurableSet_le hD measurable_const), fun x => ?_⟩
  by_cases hx : D x ≤ H
  · simpa [ThreeComparison.cut, hx] using hU.bounds x
  · simp [ThreeComparison.cut, hx, hB]

theorem Test.comp {A : Type*} [MeasurableSpace A] {f : A → X}
    (hU : Test B U) (hf : Measurable f) : Test B (fun a => U (f a)) :=
  ⟨hU.meas.comp hf, fun a => hU.bounds (f a)⟩

theorem Test.integrable (hU : Test B U) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable U μ := by
  apply Integrable.of_bound hU.meas.aestronglyMeasurable B
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hU.bounds x).1]
    exact (hU.bounds x).2

theorem Test.smooth_integrable (hU : Test B U)
    (ha : Measurable (Function.uncurry act))
    (π : Measure G) [IsFiniteMeasure π] (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (smooth π act U) μ :=
  ((hU.comp ha).integrable (μ.prod π)).integral_prod_left

/-- Fubini and invariance of the reference measure remove the smoothing. -/
theorem smooth_integral [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hU : Test B U) (ha : Measurable (Function.uncurry act))
    (hinv : ∀ᵐ h ∂π, MeasurePreserving (fun x => act x h) μ μ) :
    (∫ x, smooth π act U x ∂μ) = ∫ x, U x ∂μ := by
  have hi : Integrable (Function.uncurry fun x h => U (act x h)) (μ.prod π) :=
    (hU.comp ha).integrable (μ.prod π)
  calc
    _ = ∫ h, ∫ x, U (act x h) ∂μ ∂π := integral_integral_swap hi
    _ = ∫ _h, (∫ x, U x ∂μ) ∂π := by
      apply integral_congr_ae
      filter_upwards [hinv] with h hh
      exact (integral_map hh.measurable.aemeasurable hU.meas.aestronglyMeasurable).symm.trans
        (by rw [hh.map_eq])
    _ = _ := by simp

/-- The error from deleting the reference cusp is bounded by B times its mass. -/
theorem cut_loss [IsProbabilityMeasure μ] (hU : Test B U)
    (hB : 0 ≤ B) (hD : Measurable D) (H : ℝ) :
    (∫ x, U x ∂μ) - (∫ x, cut D H U x ∂μ) ≤ B * μ.real {x | H < D x} := by
  let S := {x | H < D x}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hD
  have hcut := (hU.cut hB hD H).integrable μ
  rw [← integral_sub (hU.integrable μ) hcut]
  calc
    _ ≤ ∫ x, S.indicator (fun _ => B) x ∂μ := by
      apply integral_mono ((hU.integrable μ).sub hcut) ((integrable_const B).indicator hs)
      intro x
      change U x - cut D H U x ≤ S.indicator (fun _ => B) x
      rcases le_or_gt (D x) H with hx | hx
      · simp [S, cut, hx, not_lt.mpr hx]
      · simpa [S, cut, hx, not_le.mpr hx] using (hU.bounds x).2
    _ = _ := by rw [integral_indicator_const B hs, smul_eq_mul, mul_comm]

omit [MeasurableSpace X] in
/-- The displacement of the height is needed only on the perturbed
sublevel set. The topological support includes its closure. -/
theorem compact_cut [TopologicalSpace X] [T2Space X]
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ h ∂π, D (act x h) ≤ H → D x ≤ 2 * H)
    (U : X → ℝ) :
    HasCompactSupport (smooth π act (cut D H U)) := by
  refine HasCompactSupport.intro hk ?_
  intro x hx
  change ¬ D x ≤ 2 * H at hx
  unfold smooth
  calc
    _ = ∫ _h, (0 : ℝ) ∂π := by
      apply integral_congr_ae
      filter_upwards [hmove x] with h hh
      simp [cut, mt hh hx]
    _ = _ := by simp

/-- The lower test can be truncated since the target is nonnegative. -/
theorem minorant [IsProbabilityMeasure π]
    (hU : Test B U) (hF : Test B F) (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act))
    (hlo : ∀ x, ∀ᵐ h ∂π, U (act x h) ≤ F x) (H : ℝ) :
    smooth π act (cut D H U) ≤ F := by
  intro x
  have hx : Measurable (fun h => act x h) :=
    ha.comp (measurable_const.prodMk measurable_id)
  calc
    smooth π act (cut D H U) x ≤ ∫ _h, F x ∂π := by
      apply integral_mono_ae (((hU.cut hB hD H).comp hx).integrable π)
        (integrable_const _)
      filter_upwards [hlo x] with h hh
      change cut D H U (act x h) ≤ F x
      by_cases hy : D (act x h) ≤ H
      · simpa [cut, hy] using hh
      · simpa [cut, hy] using (hF.bounds x).1
    _ = F x := by simp

/-- The majorant uses the compact test for the complementary function.
The constant B itself need not have compact support. -/
theorem majorant [IsProbabilityMeasure π]
    (hV : Test B V) (hF : Test B F) (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act))
    (hhi : ∀ x, ∀ᵐ h ∂π, F x ≤ V (act x h)) (H : ℝ) :
    F ≤ fun x => B - smooth π act (cut D H (fun y => B - V y)) x := by
  have he : ∀ x, ∀ᵐ h ∂π, B - V (act x h) ≤ B - F x := by
    intro x
    filter_upwards [hhi x] with h hh using sub_le_sub_left hh B
  intro x
  exact le_sub_comm.mp (minorant hV.compl hF.compl hB hD ha he H x)

variable [TopologicalSpace X] [T2Space X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

/-- A one-sided comparison from an estimate on one compact test.
The only tail input concerns the reference measure μ. -/
theorem compare_lower
    (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act))
    (hinv : ∀ᵐ h ∂π, MeasurePreserving (fun x => act x h) μ μ)
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ h ∂π, D (act x h) ≤ H → D x ≤ 2 * H)
    (htail : μ.real {x | H < D x} ≤ τ)
    (hU : Test B U) (hF : Test B F)
    (hlo : ∀ x, ∀ᵐ h ∂π, U (act x h) ≤ F x)
    (hcompact : HasCompactSupport (smooth π act (cut D H U)) →
      |(∫ x, smooth π act (cut D H U) x ∂ν) -
       (∫ x, smooth π act (cut D H U) x ∂μ)| ≤ B * ε) :
    (∫ x, U x ∂μ) - B * (τ + ε) ≤ ∫ x, F x ∂ν := by
  have hcut := (cut_loss (μ := μ) hU hB hD H).trans
    (mul_le_mul_of_nonneg_left htail hB)
  have he := (abs_le.mp (hcompact (compact_cut hk hmove U))).1
  rw [smooth_integral (hU.cut hB hD H) ha hinv] at he
  have hl := integral_mono ((hU.cut hB hD H).smooth_integrable ha π ν)
    (hF.integrable ν) (minorant hU hF hB hD ha hlo H)
  rw [mul_add]
  linarith only [hcut, he, hl]

/-- Equation (4). U, F, V stand for the contracted, original and enlarged
tests. The external bound is requested only for the compact smoothings of
the two cutoffs, never for a noncompact majorant. Its size per unit bound
is ε, while τ bounds the reference mass above the cutoff. -/
theorem comparison
    (hB : 0 ≤ B) (hD : Measurable D)
    (ha : Measurable (Function.uncurry act))
    (hinv : ∀ᵐ h ∂π, MeasurePreserving (fun x => act x h) μ μ)
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ h ∂π, D (act x h) ≤ H → D x ≤ 2 * H)
    (htail : μ.real {x | H < D x} ≤ τ)
    (hU : Test B U) (hF : Test B F) (hV : Test B V)
    (hsand : ∀ x, ∀ᵐ h ∂π, U (act x h) ≤ F x ∧ F x ≤ V (act x h))
    (hcompact : ∀ W : X → ℝ, Test B W →
      HasCompactSupport (smooth π act (cut D H W)) →
      |(∫ x, smooth π act (cut D H W) x ∂ν) -
       (∫ x, smooth π act (cut D H W) x ∂μ)| ≤ B * ε) :
    (∫ x, U x ∂μ) - B * (τ + ε) ≤ (∫ x, F x ∂ν) ∧
    (∫ x, F x ∂ν) ≤ (∫ x, V x ∂μ) + B * (τ + ε) := by
  constructor
  · exact compare_lower hB hD ha hinv hk hmove htail hU hF
      (fun x => (hsand x).mono fun _ hh => hh.1) (hcompact U hU)
  · have he : ∀ x, ∀ᵐ h ∂π, B - V (act x h) ≤ B - F x := by
      intro x
      filter_upwards [hsand x] with h hh using sub_le_sub_left hh.2 B
    have h := compare_lower hB hD ha hinv hk hmove htail hV.compl hF.compl he
      (hcompact _ hV.compl)
    rw [integral_sub (integrable_const _) (hV.integrable μ),
      integral_sub (integrable_const _) (hF.integrable ν)] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith only [h]

/-- Equation (4) with the three analytic estimates separated. The predicate
admissible specifies the regularity on the lifted space required in (1).
The external constants for the tail, norm and discrepancy are independent.
The norm bound is a hypothesis about the smoothings of bounded Borel tests. -/
theorem comparison_of_sobolev
    (d : ℕ) (κ δ p cTail cNorm cEq : ℝ)
    (admissible : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ)
    (hB : 0 ≤ B) (hc : 0 ≤ cEq) (hp : 0 < p)
    (hD : Measurable D) (ha : Measurable (Function.uncurry act))
    (hinv : ∀ᵐ h ∂π, MeasurePreserving (fun x => act x h) μ μ)
    (hk : IsCompact {x | D x ≤ 2 * H})
    (hmove : ∀ x, ∀ᵐ h ∂π, D (act x h) ≤ H → D x ≤ 2 * H)
    (hU : Test B U) (hF : Test B F) (hV : Test B V)
    (hsand : ∀ x, ∀ᵐ h ∂π, U (act x h) ≤ F x ∧ F x ≤ V (act x h))
    (htail : μ.real {x | H < D x} ≤ Real.log (2 * H) * (cTail / H ^ 2))
    (hnorm : ∀ W : X → ℝ, Test B W →
      admissible (smooth π act (cut D H W)) ∧
      N (smooth π act (cut D H W)) ≤
        B * (cNorm * (δ ^ d)⁻¹ * H ^ (d - 1) * Real.log (2 * H)))
    (heq : ∀ f : X → ℝ, HasCompactSupport f → admissible f →
      |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ cEq * p ^ (-κ) * N f) :
    let E := Real.log (2 * H) *
      (cTail / H ^ 2 + cEq * cNorm * p ^ (-κ) * (δ ^ d)⁻¹ * H ^ (d - 1))
    (∫ x, U x ∂μ) - B * E ≤ (∫ x, F x ∂ν) ∧
    (∫ x, F x ∂ν) ≤ (∫ x, V x ∂μ) + B * E := by
  dsimp only
  rw [mul_add (Real.log (2 * H))]
  apply comparison hB hD ha hinv hk hmove htail hU hF hV hsand
  intro W hW hsupport
  obtain ⟨hreg, hsize⟩ := hnorm W hW
  have hr : 0 ≤ cEq * p ^ (-κ) := mul_nonneg hc (Real.rpow_nonneg hp.le _)
  apply le_trans (heq _ hsupport hreg)
  apply le_trans (mul_le_mul_of_nonneg_left hsize hr)
  exact le_of_eq (by ring)

end

end GrossCrossings.Directional.ThreeComparison
