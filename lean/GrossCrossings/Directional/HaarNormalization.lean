import GrossCrossings.Directional.HaarDisintegration
import GrossCrossings.Directional.HaarChartDomain
import GrossCrossings.Directional.HaarOne
import GrossCrossings.Directional.HaarStep
import GrossCrossings.Directional.HaarEdge

/-! # Arithmetic normalization of the cone Haar measure

First integrate on an infinite-volume stabilizer domain. The first
column then supplies the mean for primitive vectors, and summing their
positive multiples gives the mean for all nonzero vectors. Fatou and
a residue-class bound identify the total mass without assuming finiteness.
-/
namespace GrossCrossings.Directional.HaarNormalization
open MeasureTheory Set WindowBasis HaarGroup HaarChartDomain
open HaarUnfold (Γ)
open scoped ENNReal
noncomputable section
variable {n : ℕ}

theorem column [NeZero n] [MeasurableSpace (G n)] [BorelSpace (G n)]
    [MeasurableSpace (G (n+1))] [BorelSpace (G (n+1))]
    {D : Set (G n)} (hm : MeasurableSet D) (R : ℝ) :
    (∫⁻ g in T D, (Metric.closedBall (0 : E (n+1)) R).indicator 1
      (columns g 0) ∂surfaceSL (n+1)) =
      surfaceSL n D * volume (Metric.closedBall (0 : E (n+1)) R) := by
  let S := columns '' D
  have hs : MeasurableSet S := embedding_columns.measurableSet_image' hm
  have he : HaarCone.surface (axes n) S = surfaceSL n D := by
    rw [← surfaceSL_preimage (NeZero.pos n), preimage_image_eq _ embedding_columns.injective]
  rw [← he, ← HaarDisintegration.box hs, ← surfaceSL_preimage (by omega : 0 < n+1)]
  have hc := HaarChartBox.measurable_P hs R
  have hp := hc.preimage embedding_columns.measurable
  rw [← lintegral_indicator_one hp, ← lintegral_indicator (measurable_T hm)]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ T D
  · have hi : g ∈ columns ⁻¹' HaarChartBox.P S R ↔
        columns g 0 ∈ Metric.closedBall (0:E (n+1)) R :=
      ⟨fun h => h.2.2.2, fun h => ⟨hg.1,hg.2.1,hg.2.2,h⟩⟩
    rw [indicator_of_mem hg]
    by_cases hj : columns g 0 ∈ Metric.closedBall (0:E (n+1)) R
    · rw [indicator_of_mem hj, indicator_of_mem (hi.mpr hj)]
      rfl
    · rw [indicator_of_notMem hj, indicator_of_notMem (mt hi.mp hj)]
  · have hi : g ∉ columns ⁻¹' HaarChartBox.P S R :=
      fun h => hg ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [indicator_of_notMem hi, indicator_of_notMem hg]

/-- This holds for every fundamental domain, including ones selected only a.e. -/
theorem mass (hn : 1 ≤ n) :
    ∀ [_m : MeasurableSpace (G n)] [BorelSpace (G n)] {D : Set (G n)},
    IsFundamentalDomain (Γ n).op D (surfaceSL n) →
    surfaceSL n D = ENNReal.ofReal (HaarZeta.Z n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro m bm D hd
    rw [fundamental_one hd, HaarZeta.Z_one, ENNReal.ofReal_one]
  | succ n hn ih =>
    intro m bm D hd
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let : MeasurableSpace (G n) := borel (G n)
    have : BorelSpace (G n) := ⟨rfl⟩
    have := surfaceSL_right (by omega : 0 < n+1)
    obtain ⟨S,hm,hs,h⟩ := HaarExact.exists_domain n
    apply HaarStep.zeta hn hd (fundamental hm hs)
    intro R _
    exact (column hm R).trans (congrArg (· * volume (Metric.closedBall (0:E (n+1)) R))
      (ih (h _)))

theorem volume_real [MeasurableSpace (G n)] [BorelSpace (G n)]
    (hn : 1 ≤ n) {D : Set (G n)} (hd : IsFundamentalDomain (Γ n).op D (surfaceSL n)) :
    (surfaceSL n).real D = HaarEdge.Z n := by
  rw [Measure.real, mass hn hd, ENNReal.toReal_ofReal (HaarZeta.Z_pos n).le]
  rfl

end
end GrossCrossings.Directional.HaarNormalization
