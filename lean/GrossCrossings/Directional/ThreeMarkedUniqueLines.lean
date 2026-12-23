import GrossCrossings.Directional.ThreeBoxLattice
import GrossCrossings.Directional.ThreeIncidence

/-!
# Uniqueness of minimizing lines below the product cutoff

The longer vector need not have length below one. The product bound
places every competitor in the saturated integer plane of the given frame.
Strict reduction there makes the two ordered lines unique.
-/

namespace GrossCrossings.Directional.ThreeMarkedUniqueLines

open ThreeSaturation ThreeMarkPerturb
open scoped RealInnerProductSpace

abbrev Space := ThreeReduced.Space

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
    {u v x y : Space}

/-- The determinant obstruction first gives the real plane, and saturation
then gives the integer plane. -/
theorem short_mem (hc : ZLattice.covolume L = 1) (h : Frame L u v)
    (hs : ‖u‖ * ‖v‖^2 < 1) (w : Space) (hw : w ∈ L) (hwv : ‖w‖ ≤ ‖v‖) :
    w ∈ ThreeReduced.integerPlane u v :=
  (ThreeIncidence.section_iff (ThreeIncidence.restrict_frame h) w).mp
    ⟨hw, ThreePlaneUnique.short_mem h.left h.right hw h.indep le_rfl le_rfl hwv
      (hs.trans_eq hc.symm)⟩

/-- The signs may be chosen independently. -/
theorem uniqueLines (hc : ZLattice.covolume L = 1) (h : Frame L u v)
    (hlt : ‖u‖ < ‖v‖) (hs : ‖u‖ * ‖v‖^2 < 1)
    (hred : 2 * |⟪u, v⟫| < ‖u‖^2) : ThreeBoxLattice.uniqueLines L u v :=
  fun _ _ h' => ThreeBoxSigns.signs h h' (short_mem hc h hs) hlt hred

/-- A second minimizing frame gives the same unsigned angular mark. -/
theorem mark_eq (hc : ZLattice.covolume L = 1) (h : Frame L u v)
    (hlt : ‖u‖ < ‖v‖) (hs : ‖u‖ * ‖v‖^2 < 1)
    (hred : 2 * |⟪u, v⟫| < ‖u‖^2) (h' : Frame L x y) :
    mark x y = mark u v :=
  (ThreeBoxSigns.marks h h' (short_mem hc h hs) hlt hred).2.2

/-- The tie convention in the observed statistic never changes the mark
in this range, even when the observed frame is chosen independently. -/
theorem observed (hc : ZLattice.covolume L = 1) (h : Frame L u v)
    (hlt : ‖u‖ < ‖v‖) (hs : ‖u‖ * ‖v‖^2 < 1)
    (hred : 2 * |⟪u, v⟫| < ‖u‖^2) (h' : Frame L x y) (B : ℝ) :
    (ThreeBoxLattice.observed B L x y).2.2 = mark u v := by
  have hu := uniqueLines hc h hlt hs hred
  have hx : ThreeBoxLattice.uniqueLines L x y := by
    intro a b hab
    obtain ⟨hx, hy⟩ := hu x y h'
    obtain ⟨ha, hb⟩ := hu a b hab
    constructor
    · rcases hx with hx | hx <;> simpa only [hx, neg_neg, or_comm] using ha
    · rcases hy with hy | hy <;> simpa only [hy, neg_neg, or_comm] using hb
  rw [ThreeBoxLattice.observed, if_pos hx]
  exact mark_eq hc h hlt hs hred h'

end GrossCrossings.Directional.ThreeMarkedUniqueLines
