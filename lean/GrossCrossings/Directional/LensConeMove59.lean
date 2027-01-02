import GrossCrossings.Directional.LensConeModel59
import GrossCrossings.Directional.LensConeAction59

/-! # Equivariance on the full disk relation

Over the axes the extended value vanishes, even if a phase is not a
pth root of unity. Away from the axes the change of representative
is exactly the original pair of scalar rotations.
-/

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

theorem cone_move {p n K : ℕ} [NeZero p] {F : S n × S n → S K}
    (he : ∀ (a b : C p) x y, F (a • x, b • y) = (a*b) • F (x,y))
    {z z' : Dom n} {a b : ℂ} (h : Move p z z' a b) :
    cone F z' = (a*b) • cone F z := by
  obtain ⟨hr, hs, _, _, ha, hb, hx, hy⟩ := h
  by_cases hz : z.1 = 0 ∨ z.2.1 = 0
  · have hz' : z'.1 = 0 ∨ z'.2.1 = 0 := by
      rw [← hr, ← hs]
      exact hz
    rw [(cone_zero_iff F z').mpr hz', (cone_zero_iff F z).mpr hz, smul_zero]
  obtain ⟨c, rfl⟩ := ha.resolve_left (fun h₁ => hz (.inl h₁))
  obtain ⟨d, rfl⟩ := hb.resolve_left (fun h₂ => hz (.inr h₂))
  have hz' : z' = rotate c d z :=
    Prod.ext hr.symm (Prod.ext hs.symm (Prod.ext (Subtype.ext hx) (Subtype.ext hy)))
  rw [hz']
  exact cone_rotate he c d z

#print axioms cone_move

end GrossCrossings.Directional.LensCone59
