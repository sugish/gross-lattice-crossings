import GrossCrossings.Directional.ThreeReduced
import GrossCrossings.Directional.ThreeSaturation
import GrossCrossings.Directional.ThreePlaneUnique

/-!
# A short plane under a change of lattice

The determinant argument places each short vector in the real image plane.
Pulling its coordinates back to the original frame then certifies integrality.
No assumption of minimality for the image frame is required.
-/

namespace GrossCrossings.Directional.ThreeBoxPlane

abbrev Space := ThreeReduced.Space

variable {L M : Submodule ℤ Space} [DiscreteTopology M] [IsZLattice ℝ M]
  {u v : Space} {A : Space ≃ₗ[ℝ] Space}

/-- A unimodular image lattice has no additional short vector outside the
integer span of the two images when their lengths are ordered and below one. -/
theorem short_plane (h : ThreeSaturation.Frame L u v) (hA : ∀ x, A x ∈ M ↔ x ∈ L)
    (hc : ZLattice.covolume M = 1) (hlt : ‖A u‖ < ‖A v‖) (h1 : ‖A v‖ < 1) :
    ∀ w ∈ M, ‖w‖ ≤ ‖A v‖ → w ∈ ThreeReduced.integerPlane (A u) (A v) := by
  intro w hw hwv
  have hi : LinearIndependent ℝ ![A u, A v] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b hab
    apply LinearIndependent.pair_iff.mp h.indep a b
    apply A.injective
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  have hs : ‖A u‖ * ‖A v‖ ^ 2 < ZLattice.covolume M := by
    rw [hc]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1.le)).trans_lt
      (hlt.trans h1)
  have hp := ThreePlaneUnique.short_mem ((hA u).mpr h.left) ((hA v).mpr h.right)
    hw hi le_rfl le_rfl hwv hs
  rw [ThreePlaneUnique.plane, Matrix.range_cons_cons_empty] at hp
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
  have hx : a • u + b • v ∈ L := by
    apply (hA _).mp
    rw [map_add, map_smul, map_smul]
    exact hw
  obtain ⟨m, n, he⟩ := (h.mem_plane_iff (a • u + b • v)).mp
    ⟨hx, Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩⟩
  refine ⟨m, n, ?_⟩
  simpa only [map_add, map_smul, map_zsmul] using congrArg A he

end GrossCrossings.Directional.ThreeBoxPlane
