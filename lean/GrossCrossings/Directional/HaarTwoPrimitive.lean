import GrossCrossings.Directional.HaarUnfold
import GrossCrossings.Directional.ThreeFrameRealization

/-! # A pair cut from an oriented basis spans the full plane section -/

namespace GrossCrossings.Directional.HaarTwoOrbit

open HaarUnfold ThreeFrameRealization WindowBasis

private theorem repr_two (g : G 3) (a b : ℝ) :
    (basis g).repr (a • basis g 0 + b • basis g 1) 0 = a ∧
    (basis g).repr (a • basis g 0 + b • basis g 1) 1 = b := by
  simp

/-- Saturation here means equality with all lattice points in the real plane.
It is stronger than primitivity of the two individual columns. -/
theorem columns_primitive (g : G 3) :
    (columns g 0, columns g 1) ∈ primitive (lattice g) := by
  rw [← basis_eq]
  have mem (i : Fin 3) : basis g i ∈ lattice g :=
    Submodule.subset_span (Set.mem_range_self i)
  refine ⟨mem 0, mem 1, LinearIndependent.pair_iff.mpr ?_, le_antisymm ?_ ?_⟩
  · intro a b h
    have he := repr_two g a b
    rw [h] at he
    simpa using And.intro he.1.symm he.2.symm
  · rintro x ⟨hx, hp⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp
      (show x ∈ Submodule.span ℝ ({basis g 0,basis g 1} : Set (E 3)) from hp)
    have hc := ((basis g).mem_span_iff_repr_mem ℤ _).mp hx
    obtain ⟨m,hm⟩ := hc 0
    obtain ⟨n,hn⟩ := hc 1
    rw [(repr_two g a b).1] at hm
    rw [(repr_two g a b).2] at hn
    change (m : ℝ) = a at hm
    change (n : ℝ) = b at hn
    apply Submodule.mem_span_pair.mpr
    exact ⟨m,n,by rw [← hm,← hn,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]⟩
  · apply Submodule.span_le.mpr
    intro x hx
    have hr := Submodule.subset_span (R := ℝ) hx
    refine ⟨?_,hr⟩
    rcases hx with rfl | hx
    · exact mem 0
    · rw [Set.mem_singleton_iff] at hx
      exact hx.symm ▸ mem 1

end GrossCrossings.Directional.HaarTwoOrbit
