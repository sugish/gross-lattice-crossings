import GrossCrossings.Directional.QuaternionPresentation

/-!
# Changing the second parameter by a quadratic norm

For symbols with the same first parameter, a rational solution of the
norm equation gives an explicit isomorphism fixing the first generator.
The solution is part of the input. No local-global principle is used.
-/

namespace GrossCrossings.Directional.GrossBridge

variable {a b d : ℕ}

section
variable (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (x y : ℚ)
    (h : (b : ℚ) / d = x ^ 2 + a * y ^ 2)

/-- Send the second generator to (x + y i) j in the target symbol. -/
noncomputable def sharedSlotEquiv :
    QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(d : ℚ)) := by
  refine quaternionEquiv _ (by rw [QuaternionAlgebra.finrank_eq_four])
    ⟨0, 1, 0, 0⟩ ⟨0, 0, x, y⟩ ha hb ?_ ?_ ?_
  · change _ = (⟨-(a : ℚ), 0, 0, 0⟩ : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(d : ℚ)))
    apply QuaternionAlgebra.ext <;> simp
  · have hd' : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
    change _ = (⟨-(b : ℚ), 0, 0, 0⟩ : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(d : ℚ)))
    rw [(div_eq_iff hd'.ne').mp h]
    apply QuaternionAlgebra.ext <;> simp <;> ring
  · apply QuaternionAlgebra.ext <;> simp

@[simp] theorem sharedSlotEquiv_i :
    sharedSlotEquiv ha hb hd x y h ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ := by
  simp [sharedSlotEquiv, quaternionEquiv, QuaternionAlgebra.Basis.lift]

@[simp] theorem sharedSlotEquiv_j :
    sharedSlotEquiv ha hb hd x y h ⟨0, 0, 1, 0⟩ = ⟨0, 0, x, y⟩ := by
  simp [sharedSlotEquiv, quaternionEquiv, QuaternionAlgebra.Basis.lift]

end

/-- It suffices that the ratio be a norm from the common quadratic field. -/
theorem shared_slot_of_norm (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hn : ∃ x y : ℚ, (b : ℚ) / d = x ^ 2 + a * y ^ 2) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(d : ℚ))) := by
  obtain ⟨x,y,h⟩ := hn
  exact ⟨sharedSlotEquiv ha hb hd x y h⟩

end GrossCrossings.Directional.GrossBridge
