import GrossCrossings.Directional.WindowIntegral

/-!
# From short integral bases to ordered frames in the ball

Prescribing a nonzero determinant forces independence over the reals.
Below the index-two cutoff, the same frame is automatically a basis
over the integers. Neither primitivity nor a basis extension is required
in the definition of the target set.
-/

open Module MeasureTheory

namespace GrossCrossings.Directional.WindowFrames

open WindowIntegral

variable {n : ℕ} {L : Submodule ℤ (Space n)} [DiscreteTopology L] [IsZLattice ℝ L]

/-- Forgetting the integral basis structure is a bijection at any
prescribed nonzero determinant in the short range. -/
noncomputable def orderedEquiv (e : Basis (Fin n) ℝ (Space n)) (b t : ℝ)
    (hvol : ZLattice.covolume L = 1) (ht : t ≠ 0) (hb : b ^ n < 2) :
    {B : Basis (Fin n) ℤ L //
      (∀ i, ‖(B i : Space n)‖ ≤ b) ∧ e.det (fun i => (B i : Space n)) = t} ≃
    {w : Fin n → Space n // (∀ i, w i ∈ L) ∧ (∀ i, ‖w i‖ ≤ b) ∧ e.det w = t} := by
  refine Equiv.ofBijective
    (fun B => ⟨fun i => (B.val i : Space n), fun i => (B.val i).property, B.property⟩) ?_
  constructor
  · intro B C h
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  · rintro ⟨w, hw, hshort, he⟩
    have hunit : IsUnit (e.det w) := by
      rw [he]
      exact isUnit_iff_ne_zero.mpr ht
    have hli := (e.is_basis_iff_det.mpr hunit).1
    obtain ⟨C, hC⟩ := short_basis hvol hw hli hshort hb
    refine ⟨⟨C, ?_, ?_⟩, Subtype.ext (funext hC)⟩
    · intro i
      rw [hC]
      exact hshort i
    · rw [show (fun i => (C i : Space n)) = w from funext hC, he]

end GrossCrossings.Directional.WindowFrames
