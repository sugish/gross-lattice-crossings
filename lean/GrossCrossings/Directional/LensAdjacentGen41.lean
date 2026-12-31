import Mathlib.GroupTheory.Perm.Sign

/-! # Induction on permutations by adjacent transpositions -/

namespace GrossCrossings.Directional.LensAdjacentGen41

/-- A multiplicatively closed property of adjacent transpositions and the
identity holds for all permutations, including on the empty index set. -/
theorem induction {t : ℕ} (P : Equiv.Perm (Fin t) → Prop) (h1 : P 1)
    (hm : ∀ σ τ, P σ → P τ → P (σ * τ))
    (ha : ∀ (j : ℕ) (hj : j + 1 < t),
      P (Equiv.swap (⟨j, by omega⟩ : Fin t) ⟨j + 1, hj⟩))
    (σ : Equiv.Perm (Fin t)) : P σ := by
  cases t with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact h1
  | succ n =>
    let M : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := P
        one_mem' := h1
        mul_mem' := fun {x y} => hm x y }
    have htop : ⊤ ≤ M := by
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ha i.val (Nat.succ_lt_succ i.isLt)
    exact htop (show σ ∈ (⊤ : Submonoid _) from trivial)

#print axioms induction

end GrossCrossings.Directional.LensAdjacentGen41
