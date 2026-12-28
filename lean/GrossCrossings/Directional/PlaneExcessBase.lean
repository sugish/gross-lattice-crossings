import GrossCrossings.Directional.PlaneExcessMean
import GrossCrossings.Directional.ThreeEvaluatedLaw

/-! # The companion terms in the rank-two base polynomial -/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory ThreeZetaIntensity ThreeFrameRealization ThreeIncidence HaarUnfold
open HaarGroup (surfaceSL)
open scoped ENNReal Real
noncomputable section

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}
    (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)) {b : ℝ}

include hD

/-- The number of planes spanned by pairs of short lines. -/
theorem plane_mean (hb : 0 < b) :
    Integrable (fun g => ((ThreePlaneUnique.planes (lattice g) b b).ncard : ℝ))
      (HaarLaw.probability D) ∧
      (∫ g, ((ThreePlaneUnique.planes (lattice g) b b).ncard : ℝ) ∂HaarLaw.probability D) =
        (b^3)^2 / (2 * zetaThree) := by
  have hm := HaarPair.frameMean hD
  have hmean := ThreePrimitiveLaw.reduced_mean lattice hm ThreeEvaluatedLaw.sector
  have hi := ThreeJointLaw.count_integrable lattice zetaThree_pos hmean hb le_rfl
  have hr := ThreePrimitiveLaw.ae_regular lattice hm b b
  have he : ∀ᵐ g ∂HaarLaw.probability D, (frames (lattice g) b b).ncard =
      4 * (ThreePlaneUnique.planes (lattice g) b b).ncard :=
    hr.mono (fun _ h => count_frames le_rfl h.1)
  obtain ⟨hI,hM⟩ := ThreePlaneCount.frame_mean (F := fun g => (frames (lattice g) b b).ncard) hi he
  refine ⟨hI,hM.trans ((hmean _ _ hb le_rfl).trans ?_)⟩
  rw [ThreeFrameIntegral.joint_eq]
  ring

/-- The primitive first columns include both signs. -/
theorem primitive_mean (hb : 0 ≤ b) :
    (∫⁻ g, HaarRadialSum.primitiveSum b g ∂HaarLaw.probability D) =
      ENNReal.ofReal (4 * π * b^3 / (3 * zetaThree)) := by
  let : MeasurableSpace (G 2) := borel (G 2)
  have : BorelSpace (G 2) := ⟨rfl⟩
  have := HaarGroup.surfaceSL_right (by decide : 0 < 3)
  obtain ⟨S,hm,hs,h⟩ := HaarExact.exists_domain 2
  have ht := HaarChartDomain.fundamental hm hs
  have hcol : (∫⁻ g in D, HaarRadialSum.primitiveSum b g ∂surfaceSL 3) =
      surfaceSL 2 S * volume (Metric.closedBall (0 : ThreeNull.E) b) :=
    (HaarColumn.closedBall (by decide : 1 ≤ 2) hD ht b).symm.trans
      (HaarNormalization.column hm b)
  have hvol : surfaceSL 2 S = ENNReal.ofReal zetaTwo := by
    rw [HaarNormalization.mass (by decide : 1 ≤ 2) (h _)]
    norm_num [HaarZeta.Z,Finset.prod_range_succ,zetaTwo]
  rw [HaarLaw.probability,HaarEdge.normalized,lintegral_smul_measure,smul_eq_mul,
    HaarPair.inverse_mass hD,hcol,hvol,EuclideanSpace.volume_closedBall_fin_three,
    primitiveIntensity, ← ENNReal.ofReal_pow hb]
  have h₂ := zetaTwo_pos
  have h₃ := zetaThree_pos
  rw [← ENNReal.ofReal_mul (pow_nonneg hb _),← ENNReal.ofReal_mul h₂.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end
end GrossCrossings.Directional.PlaneExcess
