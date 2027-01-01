import GrossCrossings.Directional.LensPhases40
import GrossCrossings.Directional.LensSphere31
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # One path of coefficients for a countable family of complex automorphisms -/

namespace GrossCrossings.Directional.LensPencil45

open LensSphere31

/-- Avoid all eigenvalues at once. Adding the scalar 1 to the test set
also prevents simultaneous vanishing of the two coefficients. -/
theorem pencil {ι : Type} [Countable ι] {n : ℕ} (M : ι → E n ≃ₗ[ℂ] E n) :
    ∃ c : Path ((1 : ℂ), (0 : ℂ)) (0, 1), ∀ i t (v : E n), v ≠ 0 →
      (c t).1 • M i v + (c t).2 • v ≠ 0 := by
  let f : ι → Module.End ℂ (E n) := fun i => (M i).toLinearMap
  let S := insert (1 : ℂ) (⋃ i, {μ : ℂ | (f i).HasEigenvalue μ})
  have hS : S.Countable :=
    (Set.countable_iUnion fun i => (f i).finite_hasEigenvalue.countable).insert _
  let _ : Countable S := hS.to_subtype
  have hn (x : S) : x.val ≠ 0 := by
    intro he
    have hx : (0 : ℂ) ∈ S := he ▸ x.property
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact zero_ne_one h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    change (f i).HasEigenvalue 0 at hi
    obtain ⟨v, hv⟩ := hi.exists_hasEigenvector
    apply hv.2
    apply (M i).injective
    rw [map_zero]
    exact hv.apply_eq_smul.trans (zero_smul ℂ v)
  obtain ⟨c, hc⟩ := LensPhases40.coefficients (fun x : S => x.val) (fun _ => 1) hn
    (fun _ => one_ne_zero)
  refine ⟨c, ?_⟩
  intro i t v hv h
  by_cases h₁ : (c t).1 = 0
  · rw [h₁, zero_smul, zero_add] at h
    have h₂ := (smul_eq_zero.mp h).resolve_right hv
    apply hc ⟨1, Set.mem_insert _ _⟩ t
    simp only [h₁, h₂, zero_mul, zero_add]
  let μ := (c t).1⁻¹ * -(c t).2
  have he : M i v = μ • v := by
    unfold μ
    rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ h₁]
  have hm : (f i).HasEigenvalue μ :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  apply hc ⟨μ, Set.mem_insert_iff.mpr (.inr (Set.mem_iUnion.mpr ⟨i, hm⟩))⟩ t
  change (c t).1 * ((c t).1⁻¹ * -(c t).2) + (c t).2 * 1 = 0
  rw [← mul_assoc, mul_inv_cancel₀ h₁, one_mul, mul_one, neg_add_cancel]

#print axioms pencil

end GrossCrossings.Directional.LensPencil45
