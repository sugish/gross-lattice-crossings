import GrossCrossings.Directional.LensSphere31

/-!
# Tags from equivariant complex frames

Transport the vector supported on the first coordinate from the frame at
`-y` to the frame at `x`. On the antidiagonal these frames coincide.
-/

namespace GrossCrossings.Directional.LensFrame31

open GrossCrossings.Directional.LensSphere31

/-- A continuous equivariant frame yields a nowhere zero tag transforming
by the relative scalar. Every root of unity works as the first coordinate. -/
theorem exists_tag {p n k : ℕ} [NeZero p]
    (ρ : S n → ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (hρ : Continuous (fun z : S n × (Fin k → ℂ) => ρ z.1 z.2))
    (hi : Continuous (fun z : S n × (Fin k → ℂ) => (ρ z.1).symm z.2))
    (he : ∀ (a : C p) x v, ρ (a • x) v = (a.val : ℂ) • ρ x v)
    (hk : 0 < k) (w : C p) :
    ∃ B : S n × S n → Fin k → ℂ, Continuous B ∧
      (∀ z, B z ≠ 0) ∧
      (∀ (a b : C p) x y i, B (a • x, b • y) i = ((a⁻¹ * b).val : ℂ) * B (x, y) i) ∧
      ∀ x i, B (x, -x) i = if i.val = 0 then (w.val : ℂ) else 0 := by
  let v : Fin k → ℂ := fun i => if i.val = 0 then (w.val : ℂ) else 0
  have hv : v ≠ 0 := by
    intro h
    apply w.val.ne_zero
    simpa [v] using congrFun h ⟨0, hk⟩
  let B : S n × S n → Fin k → ℂ := fun z => (ρ z.1).symm (ρ (-z.2) v)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun z : S n × S n => ρ (-z.2) v) :=
      hρ.comp (continuous_snd.neg.prodMk (continuous_const (y := v)))
    exact hi.comp (continuous_fst.prodMk hc)
  · intro z hz
    exact hv ((ρ (-z.2)).map_eq_zero_iff.mp ((ρ z.1).symm.map_eq_zero_iff.mp hz))
  · intro a b x y i
    have hneg : -(b • y) = b • (-y) := by
      apply Subtype.ext
      exact (smul_neg (b.val : ℂ) (y : E n)).symm
    have hm : (a.val : ℂ) * ((a⁻¹ * b).val : ℂ) = (b.val : ℂ) := by
      change ((a * (a⁻¹ * b)).val : ℂ) = (b.val : ℂ)
      rw [mul_inv_cancel_left]
    have ht : B (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • B (x, y) := by
      apply (ρ (a • x)).injective
      dsimp only [B]
      rw [LinearEquiv.apply_symm_apply, hneg, he b, he a, map_smul,
        LinearEquiv.apply_symm_apply, ← mul_smul, hm]
    exact congrFun ht i
  · intro x i
    simp [B, v]

#print axioms exists_tag

end GrossCrossings.Directional.LensFrame31
