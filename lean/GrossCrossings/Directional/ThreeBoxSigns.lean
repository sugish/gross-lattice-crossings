import GrossCrossings.Directional.ThreeSaturation
import GrossCrossings.Directional.ThreeReduced
import GrossCrossings.Directional.ThreeMarkPerturb

/-!
# Independence of the mark from the minimizing frame

The two successive lengths agree for any two minimizing frames.
If every lattice vector up to the second minimum lies in the given
strictly reduced integer plane, the vectors agree up to signs.
-/

namespace GrossCrossings.Directional.ThreeBoxSigns

open ThreeMarkPerturb
open scoped RealInnerProductSpace

noncomputable section

abbrev Space := ThreeReduced.Space

variable {L : Submodule ℤ Space} {u v x y : Space}

/-- At least one of the two candidates is independent of the first vector. -/
theorem second_le (h : ThreeSaturation.Frame L u v) (h' : ThreeSaturation.Frame L x y) :
    ‖v‖ ≤ ‖y‖ := by
  by_cases hx : LinearIndependent ℝ ![u, x]
  · exact (h.second _ h'.left hx).trans h'.ordered
  apply h.second _ h'.right
  have hu : u ≠ 0 := h.indep.ne_zero 0
  rw [LinearIndependent.pair_iff' hu] at hx ⊢
  obtain ⟨a, ha⟩ := not_forall.mp hx
  have ha' : a • u = x := not_not.mp ha
  intro b hb
  have hx0 : x ≠ 0 := h'.indep.ne_zero 0
  have ha0 : a ≠ 0 := by
    intro e
    apply hx0
    rw [← ha', e, zero_smul]
  exact (LinearIndependent.pair_iff' hx0).mp h'.indep (b / a) (by
    rw [← ha', smul_smul, div_mul_cancel₀ _ ha0, hb])

/-- The successive lengths do not depend on choices, even in a tie. -/
theorem lengths (h : ThreeSaturation.Frame L u v) (h' : ThreeSaturation.Frame L x y) :
    ‖x‖ = ‖u‖ ∧ ‖y‖ = ‖v‖ :=
  ⟨le_antisymm (h'.first _ h.left (h.indep.ne_zero 0))
      (h.first _ h'.left (h'.indep.ne_zero 0)),
    le_antisymm (second_le h' h) (second_le h h')⟩

/-- Strict reduction and the plane condition fix both vectors up to signs. -/
theorem signs (h : ThreeSaturation.Frame L u v) (h' : ThreeSaturation.Frame L x y)
    (hplane : ∀ w ∈ L, ‖w‖ ≤ ‖v‖ → w ∈ ThreeReduced.integerPlane u v)
    (hlen : ‖u‖ < ‖v‖) (hred : 2 * |⟪u, v⟫| < ‖u‖ ^ 2) :
    (x = u ∨ x = -u) ∧ (y = v ∨ y = -v) := by
  obtain ⟨hs, ht⟩ := lengths h h'
  exact ThreeReduced.minimizing_pair_signs (norm_pos_iff.mpr (h.indep.ne_zero 0))
    hlen hred (hplane _ h'.left (hs.le.trans hlen.le)) (hplane _ h'.right ht.le)
    h'.indep hs.le ht.le

/-- All choices give the same two lengths and angular mark in the strict case. -/
theorem marks (h : ThreeSaturation.Frame L u v) (h' : ThreeSaturation.Frame L x y)
    (hplane : ∀ w ∈ L, ‖w‖ ≤ ‖v‖ → w ∈ ThreeReduced.integerPlane u v)
    (hlen : ‖u‖ < ‖v‖) (hred : 2 * |⟪u, v⟫| < ‖u‖ ^ 2) :
    ‖x‖ = ‖u‖ ∧ ‖y‖ = ‖v‖ ∧ mark x y = mark u v := by
  obtain ⟨hs, ht⟩ := lengths h h'
  refine ⟨hs, ht, ?_⟩
  obtain ⟨hx, hy⟩ := signs h h' hplane hlen hred
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [hx, hy, mark, inner_neg_left, inner_neg_right]

end

end GrossCrossings.Directional.ThreeBoxSigns
