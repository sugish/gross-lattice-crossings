import PISum
import PIImprimitive
import PIAlign
import PIError
import PIHeight

/-!
# From the original primitive formula to the strict model
Split the residual into the change of level and integer endpoint,
the primitive formula, and the two possible horizontal endpoints.
Only 2 ≤ T ≤ x is needed. No estimate when T > x is inferred.
-/
noncomputable section
namespace FromPI
open GrossTail24 ExplicitInput Filter Topology ResidueCount Variance

theorem matched_of (h : PI.ExplicitFormula) : Matched := by
  intro χ d hd
  obtain ⟨C,hC,hM⟩ := VerifiedZeros.bins
  have hi := imprimitive χ d hd
  have hm := main_error h χ d hd
  have he := ends hC hM χ d hd
  unfold negligible at hi hm he ⊢
  have htot := (hi.add hm).add he
  simp only [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards with u
  have hx : 0 < (d : ℝ) * Real.exp u := by positivity
  rw [FromPI.align χ _ _ hx, err]
  ring

end FromPI
end
#print axioms FromPI.matched_of
