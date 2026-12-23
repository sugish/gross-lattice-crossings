import GrossCrossings.Directional.ThreePrimitiveLaw

/-! # Compatibility of local angle choices in the strict region -/

namespace GrossCrossings.Directional.ThreeAngleUnique

open ThreeIncidence ThreeFrameRealization ThreeMarkPerturb
open scoped RealInnerProductSpace

/-- Two strict primitive pairs give the same unsigned mark. Apply the
incidence equivalence with the test that the mark equals the second
pair's mark. This avoids a second proof of uniqueness up to signs. -/
theorem mark_eq {L : Lattice} [DiscreteTopology L] [IsZLattice ℝ L] {v w x y : Space}
    (hc : ZLattice.covolume L = 1)
    (hvw : (v,w) ∈ primitive L) (hv : ‖v‖ < ‖w‖) (hs : ‖v‖ * ‖w‖ ^ 2 < 1)
    (ha : 2 * |⟪v, w⟫| < ‖v‖ ^ 2)
    (hxy : (x,y) ∈ primitive L) (hx : ‖x‖ < ‖y‖) (ht : ‖x‖ * ‖y‖ ^ 2 < 1)
    (hb : 2 * |⟪x, y⟫| < ‖x‖ ^ 2) : mark v w = mark x y := by
  have h₁ : (v,w) ∈ frames L ‖v‖ ‖w‖ := by
    rw [ThreePrimitiveLaw.frames_eq]
    exact ⟨hvw, hv.le, ha.le, le_rfl, le_rfl⟩
  have h₂ : (x,y) ∈ frames L ‖x‖ ‖y‖ := by
    rw [ThreePrimitiveLaw.frames_eq]
    exact ⟨hxy, hx.le, hb.le, le_rfl, le_rfl⟩
  exact ((marked_iff hc (ambient_frame hc h₁.1 hs) hv ha hs.ne
    (fun _ _ z => z = mark x y) x y).mp ⟨h₂.1, ht, rfl⟩).2.2

end GrossCrossings.Directional.ThreeAngleUnique
