import GrossCrossings.Directional.QuaternionPresentation

/-!
# From a rational isometry of pure norms to a quaternion equivalence

The first two coordinate vectors and their sum suffice to recover the
generator relations. Their images determine the image of the third
generator by multiplication. No orientation condition on the given
isometry is needed. Existence of the rational isometry is an input.
-/

namespace GrossCrossings.Directional.GrossBridge

variable {K : Type*} [Field K] {a b c d : ℕ}

/-- Reduced norm restricted to the pure part of the symbol (-a,-b). -/
def symbolPureNorm (a b : ℕ) (v : Fin 3 → K) : K :=
  (a : K) * v 0 ^ 2 + (b : K) * v 1 ^ 2 + (a : K) * (b : K) * v 2 ^ 2

/-- The quaternion with the prescribed pure coordinates and zero real part. -/
def symbolPure (a b : ℕ) (v : Fin 3 → K) :
    QuaternionAlgebra K (-(a : K)) 0 (-(b : K)) :=
  ⟨0, v 0, v 1, v 2⟩

theorem symbolPure_add (a b : ℕ) (v w : Fin 3 → K) :
    symbolPure a b (v + w) = symbolPure a b v + symbolPure a b w := by
  apply QuaternionAlgebra.ext <;> simp [symbolPure]

theorem symbolPure_mul_self (a b : ℕ) (v : Fin 3 → K) :
    symbolPure a b v * symbolPure a b v =
      algebraMap K _ (-symbolPureNorm a b v) := by
  apply QuaternionAlgebra.ext <;> simp [symbolPure, symbolPureNorm,
    QuaternionAlgebra.algebraMap_eq] <;> ring

/-- Orthogonal pure quaternions anticommute, by expanding the square of their sum. -/
theorem symbolPure_anticommute {v w : Fin 3 → K}
    (h : symbolPureNorm a b (v + w) = symbolPureNorm a b v + symbolPureNorm a b w) :
    symbolPure a b w * symbolPure a b v = -(symbolPure a b v * symbolPure a b w) := by
  have hs := symbolPure_mul_self a b (v + w)
  rw [h, neg_add, map_add, ← symbolPure_mul_self, ← symbolPure_mul_self,
    symbolPure_add, add_mul, mul_add, mul_add, add_assoc,
    ← add_assoc (symbolPure a b v * symbolPure a b w)] at hs
  exact eq_neg_of_add_eq_zero_right (add_right_cancel ((add_left_cancel hs).trans
    (zero_add _).symm))

/-- A pair of orthogonal rational pure vectors of norms a and b supplies
the two generators of a presentation of the target symbol. -/
noncomputable def symbolEquivOfPurePair (ha : 0 < a) (hb : 0 < b) (v w : Fin 3 → ℚ)
    (hv : symbolPureNorm c d v = (a : ℚ)) (hw : symbolPureNorm c d w = (b : ℚ))
    (hvw : symbolPureNorm c d (v + w) = (a : ℚ) + (b : ℚ)) :
    QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ)) := by
  refine quaternionEquiv _ (by rw [QuaternionAlgebra.finrank_eq_four])
    (symbolPure c d v) (symbolPure c d w) ha hb ?_ ?_ ?_
  · rw [symbolPure_mul_self, hv]
  · rw [symbolPure_mul_self, hw]
  · exact symbolPure_anticommute (by rw [hvw, hv, hw])

/-- A global rational isometry of the ternary pure norms induces an
algebra equivalence between the corresponding definite symbols. -/
noncomputable def symbolEquivOfPureIsometry (ha : 0 < a) (hb : 0 < b)
    (T : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (hT : ∀ v, symbolPureNorm c d (T v) = symbolPureNorm a b v) :
    QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ)) := by
  refine symbolEquivOfPurePair ha hb (T ![1, 0, 0]) (T ![0, 1, 0]) ?_ ?_ ?_
  · rw [hT]
    simp [symbolPureNorm]
  · rw [hT]
    simp [symbolPureNorm]
  · rw [← map_add, hT]
    simp [symbolPureNorm]

end GrossCrossings.Directional.GrossBridge
