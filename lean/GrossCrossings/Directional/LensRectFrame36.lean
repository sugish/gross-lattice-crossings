import GrossCrossings.Directional.LensInterval33
import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31

/-!
# Evaluating the inverse of a cyclic frame

The first sphere and the output can have different dimensions.
All formulas use continuous families of complex linear isomorphisms.
-/

namespace GrossCrossings.Directional.LensRectFrame36

open LensSphere31

variable {p m k : ℕ} [NeZero p]

def ScalarFrame (p m k : ℕ) [NeZero p] : Prop :=
  ∃ ρ : S m → ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)),
    Continuous (fun z : S m × (Fin k → ℂ) => ρ z.1 z.2) ∧
    Continuous (fun z : S m × (Fin k → ℂ) => (ρ z.1).symm z.2) ∧
    ∀ (a : C p) x v, ρ (a • x) v = (a.val : ℂ) • ρ x v

def Rect (p m k : ℕ) [NeZero p] : Prop :=
  ∃ f : S m × S k → S k, Continuous f ∧
    ∀ (a b : C p) x y, f (a • x, b • y) = (a⁻¹*b) • f (x,y)

theorem rect (hf : ScalarFrame p m k) : Rect p m k := by
  obtain ⟨ρ, _, hi, he⟩ := hf
  let e : E k ≃ₗ[ℂ] (Fin k → ℂ) := WithLp.linearEquiv 2 ℂ _
  let g : S m × S k → E k := fun z => e.symm ((ρ z.1).symm (e (z.2 : E k)))
  have hg : Continuous g :=
    e.symm.continuous_of_finiteDimensional.comp (hi.comp (continuous_fst.prodMk
      (e.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp continuous_snd))))
  have hn (z : S m × S k) : g z ≠ 0 := by
    intro h
    exact ne_zero_of_mem_unit_sphere z.2 (e.map_eq_zero_iff.mp
      ((ρ z.1).symm.map_eq_zero_iff.mp (e.symm.map_eq_zero_iff.mp h)))
  have hs (a b : C p) (x : S m) (y : S k) :
      g (a • x,b • y) = ((a⁻¹*b).val : ℂ) • g (x,y) := by
    have hm : (a.val : ℂ) * ((a⁻¹*b).val : ℂ) = (b.val : ℂ) := by
      change ((a*(a⁻¹*b)).val : ℂ) = (b.val : ℂ)
      rw [mul_inv_cancel_left]
    apply e.injective
    apply (ρ (a • x)).injective
    dsimp only [g]
    rw [e.apply_symm_apply, LinearEquiv.apply_symm_apply, map_smul, e.apply_symm_apply,
      he, map_smul, LinearEquiv.apply_symm_apply, ← mul_smul, hm, smul_val, map_smul]
  refine ⟨fun z => LensShort31.toSphere (g z) (hn z), LensShort31.continuous_toSphere hg hn, ?_⟩
  intro a b x y
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val, hs]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

theorem prime (hp : p.Prime) (ho : Odd p) : LensData31.Difference p p p :=
  rect (p := p) (m := p) (k := p) (LensInterval33.frame hp ho)

end GrossCrossings.Directional.LensRectFrame36
