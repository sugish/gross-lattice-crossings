import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-!
# The uniform probability law on the unit cube

We use three real coordinates, so that lower boxes are ordinary closed
order intervals. The product measure gives both the coordinate marginals
and their mutual independence.
-/

namespace GrossCrossings.Directional.ThreeUniformCube

open MeasureTheory ProbabilityTheory Set

noncomputable section

abbrev E := Fin 3 → ℝ

/-- Lebesgue measure restricted to the closed unit interval. -/
def uniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0:ℝ) 1), ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩⟩

/-- The threefold product, as a probability measure on the ambient space. -/
def law : ProbabilityMeasure E :=
  ⟨Measure.pi (fun _ : Fin 3 => (uniform : Measure ℝ)), inferInstance⟩

theorem law_eq_pi :
    (law : Measure E) = Measure.pi (fun _ : Fin 3 => volume.restrict (Icc (0:ℝ) 1)) :=
  rfl

theorem marginal (j : Fin 3) :
    (law : Measure E).map (fun x : E => x j) = volume.restrict (Icc (0:ℝ) 1) :=
  (measurePreserving_eval (fun _ : Fin 3 => (uniform : Measure ℝ)) j).map_eq

theorem independent :
    iIndepFun (fun (j : Fin 3) (x : E) => x j) (law : Measure E) :=
  iIndepFun_pi (μ := fun _ : Fin 3 => (uniform : Measure ℝ))
    (X := fun _ => id) (fun _ => aemeasurable_id)

theorem cube (b : Fin 3 → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (law : Measure E).real (Icc (0 : E) b) = ∏ j, b j := by
  change (Measure.pi (fun _ : Fin 3 => (uniform : Measure ℝ)) (Icc (0:E) b)).toReal = _
  rw [← pi_univ_Icc, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  change ((volume.restrict (Icc (0:ℝ) 1)) (Icc 0 (b j))).toReal = b j
  rw [Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl (hb j).2), Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal (hb j).1]

end

end GrossCrossings.Directional.ThreeUniformCube
