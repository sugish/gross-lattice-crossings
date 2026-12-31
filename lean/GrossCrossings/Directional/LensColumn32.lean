import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensShort31

/-!
# An invariant column of the inverse frame

The last coordinate is fixed by the action when `p ≤ k`. Its inverse image
therefore gives an invariant vector, and normalization preserves the vanishing
of the first `k` coordinates of its image.
-/

namespace GrossCrossings.Directional.LensColumn32

open LensSphere31

theorem column {p k : ℕ} [NeZero p] (hpk : p ≤ k)
    (ρ : S p → ((Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ)))
    (hi : Continuous (fun z : S p × (Fin (k + 1) → ℂ) => (ρ z.1).symm z.2))
    (he : ∀ (a : C p) x v (i : Fin (k + 1)), ρ (a • x) v i =
      if i.val < p then (a.val : ℂ) * ρ x v i else ρ x v i) :
    ∃ f : S p → S (k + 1), Continuous f ∧ (∀ (a : C p) x, f (a • x) = f x) ∧
      ∀ x (i : Fin k), ρ x (WithLp.ofLp (f x : E (k + 1))) i.castSucc = 0 := by
  let e : Fin (k + 1) → ℂ := fun i => if i.val = k then 1 else 0
  have he0 : e ≠ 0 := by
    intro h
    simpa [e] using congrFun h (Fin.last k)
  let z (x : S p) : E (k + 1) := WithLp.toLp 2 ((ρ x).symm e)
  have hz (x) : ρ x (WithLp.ofLp (z x)) = e := (ρ x).apply_symm_apply e
  have hc : Continuous z :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℂ)).comp
      (hi.comp (continuous_id.prodMk (continuous_const (y := e))))
  have hn : ∀ x, z x ≠ 0 := by
    intro x h
    apply he0
    rw [← hz x, h]
    exact map_zero (ρ x)
  refine ⟨fun x => LensShort31.toSphere (z x) (hn x),
    LensShort31.continuous_toSphere hc hn, ?_, ?_⟩
  · intro a x
    have h : z (a • x) = z x := by
      apply WithLp.ofLp_injective 2
      apply (ρ (a • x)).injective
      rw [hz]
      funext i
      rw [he, hz]
      split
      · rename_i hlt
        simp [e, show i.val ≠ k by omega]
      · rfl
    exact Subtype.ext (congrArg NormedSpace.normalize h)
  · intro x i
    change ρ x ((↑(‖z x‖⁻¹) : ℂ) • WithLp.ofLp (z x)) i.castSucc = 0
    rw [map_smul, hz]
    simp [e, i.isLt.ne]

#print axioms column

end GrossCrossings.Directional.LensColumn32
