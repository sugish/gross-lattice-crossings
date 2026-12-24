import GrossCrossings.Directional.ThreeConditionalLower
import GrossCrossings.Directional.ThreePoweredBox
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three powered coordinates as lower boxes

A conditional law on lower boxes yields both positivity of the conditioning
event and the unnormalized identities used for transfer under weak convergence.
The three coordinates are in ratio, length statistic, mark order.
-/

namespace GrossCrossings.Directional.ThreeTripleBox

open MeasureTheory Set ProbabilityTheory ThreeConditionalPortmanteau ThreePoweredBox

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω} {D : Set Ω}
    {f g U : Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- The coordinate order agrees with the three-variable geometric calculation. -/
theorem box_eq (f g U : Ω → ℝ) (b : Fin 3 → ℝ) :
    box ![f, g, U] (fun _ => 0) b = closedBox f g U (b 0) (b 1) (b 2) := by
  ext ω
  simp only [box, closedBox, mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true]
  rfl

variable (hD : MeasurableSet D)
    (hlaw : ∀ X ∈ Icc (0 : ℝ) 1, ∀ Y ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      ((μ : Measure Ω)[|D]).real (closedBox f g U X Y c) = X * Y * c)

include hD hlaw

/-- The upper corner of the cube forces the denominator to be positive. -/
theorem mass_pos : 0 < (μ : Measure Ω).real D := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ht := hlaw 1 h1 1 h1 1 h1
  rw [conditional_real _ hD] at ht
  refine lt_of_le_of_ne measureReal_nonneg ?_
  intro hz
  simp [← hz] at ht

/-- No unnormalized identity or separate mass assumption is needed. -/
theorem lowerLaw : ThreeConditionalLower.LowerLaw μ D ![f, g, U] := by
  intro b hb
  have he := hlaw _ (hb 0) _ (hb 1) _ (hb 2)
  rw [conditional_real _ hD] at he
  rw [box_eq, Fin.prod_univ_three]
  exact (div_eq_iff (mass_pos hD hlaw).ne').mp he

end

end GrossCrossings.Directional.ThreeTripleBox
