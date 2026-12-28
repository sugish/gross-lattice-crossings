import GrossCrossings.Directional.HaarLaw
import GrossCrossings.Directional.ThreeZetaIntensity

/-!
# Unfolding ordered primitive pairs in dimension three

Count the full bases in one measurable strip of the third-column
fiber. The unfolding is nonnegative, so no boundedness of the set of
first two columns or integrability hypothesis is needed.
-/

namespace GrossCrossings.Directional.HaarPair

open MeasureTheory WindowBasis HaarUnfold ThreeZetaIntensity
open HaarGroup (surfaceSL)
open ThreeFrameRealization (primitive)
open scoped ENNReal
noncomputable section

theorem volume_three : HaarZeta.Z 3 = zetaTwo * zetaThree := by
  norm_num [HaarZeta.Z, Finset.prod_range_succ, zetaTwo, zetaThree]

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

theorem inverse_mass (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)) :
    (surfaceSL 3 D)⁻¹ = primitiveIntensity := by
  rw [HaarNormalization.mass (by decide : 1 ≤ 3) hD, volume_three,
    primitiveIntensity, one_div, ENNReal.ofReal_inv_of_pos (mul_pos zetaTwo_pos zetaThree_pos)]

/-- Each right translate in the strip corresponds to one ordered pair.
    The strip can have infinite measure. -/
theorem strip_mean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {s : Set (E 3 × E 3)} {T : Set (HaarGroup.Frame 3)}
    (hT : MeasurableSet T) (hV : HaarCone.surface (axes 3) T = volume s)
    (hcount : ∀ g : G 3, Measure.count (primitive (lattice g) ∩ s) =
      ∑' γ : (Γ 3).op, (columns ⁻¹' T).indicator (1 : G 3 → ℝ≥0∞) (γ • g)) :
    Measurable (fun g : G 3 => Measure.count (primitive (lattice g) ∩ s)) ∧
      (∫⁻ g, Measure.count (primitive (lattice g) ∩ s) ∂HaarLaw.probability D) =
        primitiveIntensity * volume s := by
  have : Countable (Γ 3) := countable_group 3
  have := HaarGroup.surfaceSL_right (by decide : 0 < 3)
  have hm : MeasurableSet (columns ⁻¹' T) :=
    hT.preimage HaarGroup.continuous_columns.measurable
  have hf : Measurable ((columns ⁻¹' T).indicator (1 : G 3 → ℝ≥0∞)) :=
    measurable_one.indicator hm
  simp_rw [hcount]
  refine ⟨Measurable.tsum (fun γ => hf.comp (measurable_const_smul γ)), ?_⟩
  rw [HaarLaw.probability, HaarEdge.normalized, lintegral_smul_measure, smul_eq_mul,
    inverse_mass hD, right_average hD hf, lintegral_indicator_one hm]
  exact congrArg (primitiveIntensity * ·)
    ((HaarGroup.surfaceSL_preimage (by decide : 0 < 3) T).trans hV)

end
end GrossCrossings.Directional.HaarPair
