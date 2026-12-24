import GrossCrossings.Directional.HaarUnfold
import Mathlib.GroupTheory.Coset.Basic

/-!
# The right integral orbits are exactly the fibres of the lattice map

The unit determinant of the two frames makes even a one-sided lattice
inclusion sufficient to identify the orbit. In particular the lattice map
on the quotient is injective, with no genericity assumption.
-/

namespace GrossCrossings.Directional.HaarUnfold

open WindowBasis

noncomputable section

variable {n : ℕ}

theorem lattice_le_iff (g h : G n) :
    lattice h ≤ lattice g ↔ g⁻¹ * h ∈ Γ n := by
  rw [← orbit_iff, mul_inv_cancel_left]
  change Submodule.span ℤ (Set.range (basis h)) ≤ lattice g ↔ _
  rw [basis_eq, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem lattice_mul (g : G n) (γ : Γ n) : lattice g = lattice (g * γ.val) := by
  apply le_antisymm
  · rw [lattice_le_iff, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact (Γ n).inv_mem γ.property
  · rw [lattice_le_iff, inv_mul_cancel_left]
    exact γ.property

theorem lattice_eq_iff (g h : G n) :
    lattice g = lattice h ↔ ∃ γ : Γ n, g * γ.val = h := by
  constructor
  · intro he
    exact ⟨⟨g⁻¹ * h, (lattice_le_iff g h).mp he.ge⟩, mul_inv_cancel_left _ _⟩
  · rintro ⟨γ, rfl⟩
    exact lattice_mul g γ

theorem lattice_eq_iff_coset (g h : G n) :
    lattice g = lattice h ↔ (g : G n ⧸ Γ n) = (h : G n ⧸ Γ n) := by
  rw [QuotientGroup.eq, ← lattice_le_iff]
  refine ⟨Eq.ge, fun hle => ?_⟩
  exact (lattice_eq_iff _ _).mpr
    ⟨⟨g⁻¹ * h, (lattice_le_iff g h).mp hle⟩, mul_inv_cancel_left _ _⟩

/-- The coset space embeds into the space of actual integer submodules. -/
def latticeEmbedding (n : ℕ) : (G n ⧸ Γ n) ↪ Submodule ℤ (E n) where
  toFun := Quotient.lift lattice fun g h hgh =>
    (lattice_eq_iff_coset g h).mpr (Quotient.sound hgh)
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ g =>
      induction b using Quotient.inductionOn with
      | _ h => exact (lattice_eq_iff_coset g h).mp

theorem latticeEmbedding_mk (g : G n) :
    latticeEmbedding n (g : G n ⧸ Γ n) = lattice g := rfl

end

end GrossCrossings.Directional.HaarUnfold
