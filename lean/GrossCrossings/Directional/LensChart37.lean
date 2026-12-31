import GrossCrossings.Directional.LensLocal37
import GrossCrossings.Directional.LensSkeleton36

/-!
# Scalar frames from local labels

The normalized degree sums give the base map for pulling back a scalar
frame. Both evaluation maps remain continuous on the whole parameter space.
-/

namespace GrossCrossings.Directional.LensChart37

open LensSphere31 LensSkeleton36

variable {p m P : ℕ} [NeZero p] {X : Type*} [TopologicalSpace X]

/-- A scalar frame and its inverse transform by the two opposite characters. -/
def Frame (act : C p → C p → X → X) (P : ℕ) : Prop :=
  ∃ ρ : X → ((Fin P → ℂ) ≃ₗ[ℂ] (Fin P → ℂ)),
    Continuous (fun z : X × (Fin P → ℂ) => ρ z.1 z.2) ∧
    Continuous (fun z : X × (Fin P → ℂ) => (ρ z.1).symm z.2) ∧
    (∀ u v x y, ρ (act u v x) y = ((u⁻¹ * v).val : ℂ) • ρ x y) ∧
    ∀ u v x y, (ρ (act u v x)).symm y = ((v⁻¹ * u).val : ℂ) • (ρ x).symm y

/-- Pull back a scalar frame along any continuous difference map. -/
theorem pullback {act : C p → C p → X → X}
    (h : LensRectFrame36.ScalarFrame p m P) (f : X → S m) (hf : Continuous f)
    (he : ∀ u v x, f (act u v x) = (u⁻¹ * v) • f x) : Frame act P := by
  obtain ⟨ρ, hρ, hi, hact⟩ := h
  have hc : Continuous (fun z : X × (Fin P → ℂ) => (f z.1, z.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun x => ρ (f x), hρ.comp hc, hi.comp hc, ?_, ?_⟩
  · intro u v x y
    simp only [he, hact]
  · intro u v x y
    have hmul : ((u⁻¹ * v).val : ℂ) * ((v⁻¹ * u).val : ℂ) = 1 := by
      change (((u⁻¹ * v) * (v⁻¹ * u)).val : ℂ) = 1
      rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
      rfl
    apply (ρ (f (act u v x))).injective
    rw [LinearEquiv.apply_symm_apply, he, hact, map_smul, LinearEquiv.apply_symm_apply,
      ← mul_smul, hmul, one_smul]

/-- A finite sparse family of positive weights supplies the required map
to the sphere at the skeletal cutoff. -/
theorem frame {I : Type*} [Fintype I] (hp : p.Prime) (ho : Odd p) (k : ℕ)
    (act : C p → C p → X → X) (σ : C p → C p → Equiv.Perm I)
    (w : I → X → ℝ) (d : I → Fin (2 * size p k)) (a : I → C p)
    (hw : ∀ i, Continuous (w i)) (hn : ∀ i x, 0 ≤ w i x)
    (hpos : ∀ x, ∃ i, 0 < w i x)
    (hu : ∀ x i j, d i = d j → 0 < w i x → 0 < w j x → i = j)
    (hst : ∀ u v i x, w (σ u v i) (act u v x) = w i x)
    (hd : ∀ u v i, d (σ u v i) = d i)
    (ha : ∀ u v i, a (σ u v i) = (u⁻¹ * v) * a i) :
    Frame act (p ^ stride p k) := by
  obtain ⟨f, hf, he⟩ := LensLocal37.difference act σ w d a hw hn hpos hu hst hd ha
  exact pullback (block hp ho k) f hf he

#print axioms pullback
#print axioms frame

end GrossCrossings.Directional.LensChart37
