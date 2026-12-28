import GrossCrossings.Directional.ExcessCountPlane

/-!
# The fourfold formula for the plane excess

The line count uses real spans with any nonzero short representative.
Each plane is counted once, and each line other than its shortest line
gives exactly four ordered saturated pairs away from the shear and length
ties of primitive pairs. The exceptional set is null under the primitive
frame mean formula. No full-rank assumption or small-radius condition is
needed.
-/

namespace GrossCrossings.Directional.ExcessCount

open MeasureTheory ThreeIncidence ThreeFrameRealization ThreePlaneUnique PlaneExcess
open scoped ENNReal RealInnerProductSpace

noncomputable section

/-- The sum of the number of short lines minus one in each spanned plane. -/
def excess (L : Lattice) [DiscreteTopology L] (b : ℝ) : ℕ :=
  ∑ W ∈ (finite_planes L (a := b) le_rfl).toFinset, ((lines (sliceL L W) b).ncard - 1)

theorem count {L : Lattice} [DiscreteTopology L] {b : ℝ}
    (hr : NoShear L) (hreg : Regular L b b) :
    (primitive L ∩ test b).ncard = 4 * excess L b := by
  classical
  let hF := finite_pairs L b
  let hP := finite_planes L (a := b) le_rfl
  have hmap : Set.MapsTo spanPair (↑hF.toFinset : Set (V × V)) (↑hP.toFinset : Set Plane) := by
    simpa only [Set.Finite.coe_toFinset] using pair_planes L b
  rw [Set.ncard_eq_toFinset_card _ hF, Finset.card_eq_sum_card_fiberwise hmap,
    excess, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro W hW
  have he : (↑(hF.toFinset.filter fun p => spanPair p = W) : Set (V × V)) =
      onPlane L W b := by
    ext p
    simp [onPlane]
  rw [← Set.ncard_coe_finset, he]
  exact count_plane (hP.mem_toFinset.mp hW) hr hreg

private theorem primitive_shortest {L : Lattice} {p : V × V} {b : ℝ}
    (hp : p ∈ frames L b b) : p ∈ primitive L := by
  refine ⟨hp.1.left.1, hp.1.right.1, hp.1.indep, ?_⟩
  simpa only [ThreeSaturation.plane, sliceL, spanPair, ThreePlaneUnique.plane,
    Matrix.range_cons_cons_empty, inf_assoc, inf_idem] using hp.1.saturated

theorem count_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] {c : ℝ≥0∞}
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c) (b : ℝ) :
    ∀ᵐ ω ∂μ, (primitive (Λ ω) ∩ test b).ncard = 4 * excess (Λ ω) b := by
  filter_upwards [hm.ae_regular b b] with ω h
  apply count (fun p hp => (h p hp).2.1)
  intro p hp
  obtain ⟨hne,hshear,_⟩ := h p (primitive_shortest hp)
  exact ⟨lt_of_le_of_ne hp.1.ordered hne,lt_of_le_of_ne hp.1.reduced hshear⟩

end

end GrossCrossings.Directional.ExcessCount
