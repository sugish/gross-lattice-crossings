import GrossCrossings.Directional.GrossRationalConjugacy
import GrossCrossings.Directional.OrderRational
import Mathlib.RingTheory.Localization.Module

/-!
# The rational algebra associated with a trace basis

The four integral basis elements form a rational basis of the
generated algebra. An inclusion of the second order in this algebra
therefore gives a common four-dimensional algebra, with no additional
finite-dimensionality or rational descent hypothesis.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring
noncomputable section

variable {p : ℕ} {S T : Subring H}

private def embedOrder (S : Subring H) :
    S →ₗ[ℤ] Algebra.adjoin ℚ (S : Set H) :=
  (Subring.inclusion (show S ≤ (Algebra.adjoin ℚ (S : Set H)).toSubring
    from fun _ hx => Algebra.subset_adjoin hx)).toAddMonoidHom.toIntLinearMap

/-- Extending an integral trace basis to the rational algebra generated
by the order preserves all four basis elements. -/
def rationalBasis (O : TraceBasis p S) :
    Module.Basis Four ℚ (Algebra.adjoin ℚ (S : Set H)) := by
  let A := Algebra.adjoin ℚ (S : Set H)
  let f : S →ₗ[ℤ] A := embedOrder S
  have hi : Function.Injective f := by
    intro x y h
    have he := congrArg (fun a : A => (a : H)) h
    exact Subtype.ext he
  have hl : LinearIndependent ℚ (f ∘ O.basis) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (O.basis.linearIndependent.map'
      f (LinearMap.ker_eq_bot.mpr hi))
  refine Module.Basis.mk hl ?_
  let K := Submodule.span ℚ (Set.range (f ∘ O.basis))
  have hm (x : S) : f x ∈ K := by
    rw [← O.basis.sum_repr x,map_sum]
    refine K.sum_mem (fun i _ => ?_)
    rw [map_zsmul]
    exact K.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i,rfl⟩) _
  intro z _
  obtain ⟨n,hn,hz⟩ := rational_mem_iff.mp z.property
  have he : (n : ℚ) • z = f ⟨n • z.val, hz⟩ := by
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (K.smul_mem_iff hq).mp (he.symm ▸ hm _)

theorem rational_finrank (O : TraceBasis p S) :
    Module.finrank ℚ (Algebra.adjoin ℚ (S : Set H)) = 4 := by
  rw [Module.finrank_eq_card_basis (rationalBasis O)]
  simp [Four]

theorem same_algebra (O : TraceBasis p S) (U : TraceBasis p T)
    (ht : (T : Set H) ⊆ Algebra.adjoin ℚ (S : Set H)) :
    Algebra.adjoin ℚ (T : Set H) = Algebra.adjoin ℚ (S : Set H) := by
  let A := Algebra.adjoin ℚ (S : Set H)
  have : FiniteDimensional ℚ A := Module.Finite.of_basis (rationalBasis O)
  have hh : (Algebra.adjoin ℚ (T : Set H)).toSubmodule = A.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (Algebra.adjoin_le ht : Algebra.adjoin ℚ (T : Set H) ≤ A)
      (le_of_eq ((rational_finrank O).trans (rational_finrank U).symm))
  exact Subalgebra.toSubmodule_injective hh

/-- The only ambient hypothesis required for rational conjugacy is
that the second order belongs to the rational algebra of the first. -/
theorem adjoin_isometric_iff (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T)
    (ht : (T : Set H) ⊆ Algebra.adjoin ℚ (S : Set H)) :
    InAlgebraConjugate (Algebra.adjoin ℚ (S : Set H)) S T ↔ Isometric S T := by
  have : FiniteDimensional ℚ (Algebra.adjoin ℚ (S : Set H)) :=
    Module.Finite.of_basis (rationalBasis O)
  exact rational_isometric_iff hp O U _ (fun _ hx => Algebra.subset_adjoin hx) ht

end
end GrossCrossings.Directional.GrossBridge
