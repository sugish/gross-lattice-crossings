import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval

/-! Evaluate a homotopy at a variable time. A discontinuity in the
clock is harmless wherever the entire track is constant. -/

namespace GrossCrossings.Directional.LensClockPaste43

theorem continuous_eval {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (H : Z × unitInterval → Y) (s : Z → unitInterval) (hc : Continuous H)
    (hs : ∀ z, ContinuousAt s z ∨ ∀ t, H (z,t) = H (z,0)) :
    Continuous (fun z => H (z,s z)) := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change H (z,s z) ∈ U at hz
  rcases hs z with ht | hconst
  · have h : ContinuousAt (fun w => H (w,s w)) z := by fun_prop
    exact h (hU.mem_nhds hz)
  · let bad := (H ⁻¹' U)ᶜ
    have hclosed : IsClosed (Prod.fst '' bad) :=
      isClosedMap_fst_of_compactSpace bad (hU.preimage hc).isClosed_compl
    have hgood : z ∈ (Prod.fst '' bad)ᶜ := by
      rintro ⟨⟨w,t⟩, hw, rfl⟩
      apply hw
      change H (w,t) ∈ U
      rw [hconst t, ← hconst (s w)]
      exact hz
    refine Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hgood) ?_
    intro w hw
    by_contra hu
    exact hw ⟨(w,s w), hu, rfl⟩

#print axioms continuous_eval

end GrossCrossings.Directional.LensClockPaste43
