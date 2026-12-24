import GrossCrossings.Directional.HaarUnfold
import GrossCrossings.Directional.HaarGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Measurability of the full-rank event at every radius

The witnesses are indexed by arbitrary integer arrays. No bound on
their determinant, and no restriction to the first window, is needed.
-/

namespace GrossCrossings.Directional.HaarFullBorel

open MeasureTheory WindowBasis HaarUnfold WindowMultiplicity

noncomputable section

variable {n : ℕ}

/-- The entry at j lists the integral coefficients of column j. -/
def tuple (a : Fin n → Fin n → ℤ) (g : G n) (j : Fin n) : E n :=
  ∑ i, a j i • columns g i

theorem continuous_tuple (a : Fin n → Fin n → ℤ) : Continuous (tuple a) := by
  have hc : Continuous (columns (n := n)) := HaarGroup.continuous_columns
  refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp hc).const_smul (a j i)

theorem full_iff (g : G n) (b : ℝ) :
    full (lattice g) b ↔ ∃ a : Fin n → Fin n → ℤ,
      LinearIndependent ℝ (tuple a g) ∧ ∀ j, ‖tuple a g j‖ ≤ b := by
  constructor
  · rintro ⟨v, hv, hi, hb⟩
    have hex (j : Fin n) : ∃ c : Fin n → ℤ, ∑ i, c i • columns g i = v j := by
      rw [← Submodule.mem_span_range_iff_exists_fun ℤ, ← basis_eq]
      exact hv j
    choose a ha using hex
    have he : tuple a g = v := funext ha
    exact ⟨a, he.symm ▸ hi, he.symm ▸ hb⟩
  · rintro ⟨a, hi, hb⟩
    refine ⟨tuple a g, ?_, hi, hb⟩
    intro j
    change tuple a g j ∈ Submodule.span ℤ (Set.range (basis g))
    rw [basis_eq, Submodule.mem_span_range_iff_exists_fun ℤ]
    exact ⟨a j, rfl⟩

theorem measurable_full (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (b : ℝ) :
    MeasurableSet {g : G n | full (lattice g) b} := by
  simp_rw [full_iff]
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun a => ?_
  have hi : IsOpen {v : Fin n → E n | LinearIndependent ℝ v} :=
    isOpen_setOfPred_linearIndependent
  have hb : IsClosed {v : Fin n → E n | ∀ j, ‖v j‖ ≤ b} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j).norm continuous_const
  exact (hi.measurableSet.inter hb.measurableSet).preimage (continuous_tuple a).measurable

end

end GrossCrossings.Directional.HaarFullBorel
