import GrossCrossings.Directional.ThreeNull

/-! # A marked nonshortest line and a shorter reduced companion

The pair must be saturated, which will be imposed separately by the
primitive pair count. We use a closed shear strip. Its two endpoints
are avoided almost surely by the primitive pair mean.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory ThreeNull
open scoped RealInnerProductSpace
noncomputable section

def test (b : ℝ) : Set (E × E) :=
  {p | ‖p.1‖ ≤ b ∧ ‖p.2‖ < ‖p.1‖ ∧ 2 * |⟪p.1,p.2⟫| ≤ ‖p.1‖^2}

theorem measurable_test (b : ℝ) : MeasurableSet (test b) := by
  have h : Continuous (fun p : E × E => 2 * |⟪p.1,p.2⟫|) := by fun_prop
  exact (isClosed_le continuous_fst.norm (continuous_const (y := b))).measurableSet.inter
    ((isOpen_lt continuous_snd.norm continuous_fst.norm).measurableSet.inter
      (isClosed_le h (continuous_fst.norm.pow 2)).measurableSet)

end
end GrossCrossings.Directional.PlaneExcess
