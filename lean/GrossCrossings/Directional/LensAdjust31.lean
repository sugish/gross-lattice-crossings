import GrossCrossings.Directional.LensPlan31

/-!
# Adjusting a tag along the antidiagonal

An invariant change of coordinates in the first variable preserves the
relative scalar action and can be used to prescribe the antidiagonal value.
-/

namespace GrossCrossings.Directional.LensAdjust31

open LensSphere31 LensTC30

/-- Apply the planning construction to the tag `(x,y) ↦ U x (B (x,y))`. -/
theorem from_adjustment {p n k : ℕ} [NeZero p] (ho : Odd p) (w : C p) (hw : w ≠ 1)
    (B : S n × S n → Fin k → ℂ) (hB : Continuous B) (hn : ∀ z, B z ≠ 0)
    (hact : ∀ (a b : C p) x y i, B (a • x, b • y) i = ((a⁻¹ * b).val : ℂ) * B (x, y) i)
    (U : S n → ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (hU : Continuous (fun z : S n × (Fin k → ℂ) => U z.1 z.2))
    (hinv : ∀ (a : C p) x, U (a • x) = U x)
    (hanti : ∀ x i, U x (B (x, -x)) i = if i.val = 0 then (w.val : ℂ) else 0)
    (hk : 0 < k) : tc (L p n) ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
  apply tc_le_iff.mpr
  rw [show 2 * k - 1 + 1 = k * 2 by omega]
  refine LensPlan31.plan ho w hw (fun z => U z.1 (B z))
    (hU.comp (continuous_fst.prodMk hB)) ?_ ?_ hanti
  · exact fun z hz => hn z ((U z.1).map_eq_zero_iff.mp hz)
  · intro a b x y i
    have hb : B (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • B (x, y) :=
      funext (hact a b x y)
    change U (a • x) (B (a • x, b • y)) i = ((a⁻¹ * b).val : ℂ) * U x (B (x, y)) i
    rw [hinv a x, hb, map_smul]
    rfl

#print axioms from_adjustment

end GrossCrossings.Directional.LensAdjust31
