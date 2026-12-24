import GrossCrossings.Directional.HaarGroupCone
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Initial value for the covolume recursion

In dimension one the determinant is the only coordinate. The ambient
cone over the group is therefore a copy of the half-open interval (0,1].
Its volume fixes the Haar normalization without a choice of generator.
-/

namespace GrossCrossings.Directional.HaarGroup

open MeasureTheory Set WindowBasis HaarCone

noncomputable section

theorem det_one_apply (f : Frame 1) : D (axes 1) f = f 0 0 := by
  change (matrix f).det = _
  rw [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1), matrix_apply]

theorem det_one_preserving : MeasurePreserving (D (axes 1)) volume volume := by
  rw [show D (axes 1) = (fun f : Frame 1 => f 0 0) from funext det_one_apply]
  exact (volume_preserving_funUnique (Fin 1) ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 1)).comp
      (volume_preserving_funUnique (Fin 1) (E 1)))

theorem surface_one : surface (axes 1) univ = 1 := by
  have h : sector (axes 1) 0 1 univ = D (axes 1) ⁻¹' Ioc 0 1 := by
    ext f
    simp [sector]
  rw [surface_apply _ MeasurableSet.univ, h,
    det_one_preserving.measure_preimage measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc]
  simp

variable [MeasurableSpace (G 1)] [BorelSpace (G 1)]

theorem surfaceSL_one : surfaceSL 1 univ = 1 := by
  simpa only [preimage_univ, surface_one] using
    surfaceSL_preimage (n := 1) (by decide) univ

/-- Only almost-everywhere coverage is needed because the target is a singleton. -/
theorem fundamental_one {H : Type*} [One H] [SMul H (G 1)] {s : Set (G 1)}
    (hs : IsFundamentalDomain H s (surfaceSL 1)) :
    surfaceSL 1 s = 1 := by
  have he : s =ᵐ[surfaceSL 1] univ := by
    filter_upwards [hs.ae_covers] with x hx
    obtain ⟨g,hg⟩ := hx
    rw [Subsingleton.elim (g • x) x] at hg
    exact propext ⟨fun _ => mem_univ x, fun _ => hg⟩
  exact (measure_congr he).trans surfaceSL_one

end
end GrossCrossings.Directional.HaarGroup
