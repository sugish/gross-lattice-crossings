import GrossCrossings.Directional.ThreeEmpiricalBox
import GrossCrossings.Directional.ThreeMarkedTransfer
import GrossCrossings.Directional.ThreeConditionalVector

/-!
# The distribution function of the conditional vector

A box limit for raw conditional probabilities determines the vector
law on the closed lower boxes of the unit cube. At every finite sample
the vector can be an arbitrary function when singletons are measurable.
-/

namespace GrossCrossings.Directional.ThreeVectorCdf

open MeasureTheory Filter Topology ThreeConditionalVector

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : ι → ProbabilityMeasure Ω}
    {D : Set Ω} {F : Fin 3 → Ω → ℝ} {l : Filter ι} {p : ℝ}

/-- Almost-everywhere measurability for an arbitrary statistic on a
finite empirical law. The observation map may have repetitions. -/
theorem aemeasurable_empirical [MeasurableSingletonClass Ω]
    {I Y : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Y]
    (x : I → Ω) (g : Ω → Y) : AEMeasurable g (ThreeEmpiricalBox.law x : Measure Ω) := by
  change AEMeasurable g ((Fintype.card I : ENNReal)⁻¹ •
    Measure.sum (fun j => Measure.dirac (x j)))
  apply AEMeasurable.smul_measure
  exact AEMeasurable.sum_measure (fun _ => aemeasurable_dirac)

/-- Only eventual positivity and eventual measurability enter the
identification of the vector probability with the conditional ratio. -/
theorem cdf (h : ThreeMarkedTransfer.BoxLimit ν l D p F) (hD : MeasurableSet D)
    (hf : ∀ᶠ i in l, AEMeasurable (vector F) (ν i : Measure Ω))
    (b : Fin 3 → ℝ) (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    Tendsto (fun i => (law (ν i) D F : Measure (Fin 3 → ℝ)).real (Set.Icc 0 b)) l
      (𝓝 (∏ j, b j)) := by
  refine (h.2.2 b hb).congr' ?_
  filter_upwards [h.2.1, hf] with i hi hfi
  exact (real_box hD hi hfi b).symm

/-- Finite samples require no global regularity of any of the three
coordinates. Only the conditioning event must be measurable. -/
theorem empirical_cdf [MeasurableSingletonClass Ω]
    {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {x : ∀ i, I i → Ω}
    (h : ThreeMarkedTransfer.BoxLimit (fun i => ThreeEmpiricalBox.law (x i)) l D p F)
    (hD : MeasurableSet D) (b : Fin 3 → ℝ) (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    Tendsto (fun i => (law (ThreeEmpiricalBox.law (x i)) D F :
      Measure (Fin 3 → ℝ)).real (Set.Icc 0 b)) l (𝓝 (∏ j, b j)) :=
  cdf h hD (Eventually.of_forall fun i => aemeasurable_empirical (x i) _) b hb

end

end GrossCrossings.Directional.ThreeVectorCdf
