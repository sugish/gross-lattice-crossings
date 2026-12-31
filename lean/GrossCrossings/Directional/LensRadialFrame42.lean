import GrossCrossings.Directional.LensChart37
import GrossCrossings.Directional.LensRadial42

/-! # Norm-preserving frames in Euclidean coordinates -/

namespace GrossCrossings.Directional.LensRadialFrame42

open LensSphere31 LensRadial42

variable {X : Type*} [TopologicalSpace X] {p P : ℕ}
  {act : C p → C p → X → X}

/-- Transport the chart and its inverse from coordinate functions into
complex Euclidean space, preserving their opposite transformation laws. -/
theorem linear_frame (hf : LensChart37.Frame act P) :
    ∃ T : X → (E P ≃ₗ[ℂ] E P),
      Continuous (fun z : X × E P => T z.1 z.2) ∧
      Continuous (fun z : X × E P => (T z.1).symm z.2) ∧
      (∀ a b x v, T (act a b x) v = ((a⁻¹*b).val : ℂ) • T x v) ∧
      ∀ a b x v, (T (act a b x)).symm v = ((b⁻¹*a).val : ℂ) • (T x).symm v := by
  obtain ⟨ρ, hρ, hi, he, he'⟩ := hf
  let e : E P ≃ₗ[ℂ] (Fin P → ℂ) := WithLp.linearEquiv 2 ℂ _
  have hc : Continuous e := PiLp.continuous_ofLp 2 (fun _ : Fin P => ℂ)
  have hc' : Continuous e.symm := PiLp.continuous_toLp 2 (fun _ : Fin P => ℂ)
  have hpair : Continuous (fun z : X × E P => (z.1, e z.2)) :=
    continuous_fst.prodMk (hc.comp continuous_snd)
  refine ⟨fun x => (e.trans (ρ x)).trans e.symm, hc'.comp (hρ.comp hpair),
    hc'.comp (hi.comp hpair), ?_, ?_⟩
  · intro a b x v
    change e.symm (ρ (act a b x) (e v)) = ((a⁻¹*b).val : ℂ) • e.symm (ρ x (e v))
    rw [he, map_smul]
  · intro a b x v
    change e.symm ((ρ (act a b x)).symm (e v)) =
      ((b⁻¹*a).val : ℂ) • e.symm ((ρ x).symm (e v))
    rw [he', map_smul]

/-- The radial adjustment and the adjustment of the inverse are mutual
inverses. Both evaluations are jointly continuous in the base and fiber. -/
theorem frame [NeZero p] (hf : LensChart37.Frame act P) :
    ∃ U : X → (E P ≃ E P),
      Continuous (fun z : X × E P => U z.1 z.2) ∧
      Continuous (fun z : X × E P => (U z.1).symm z.2) ∧
      (∀ x v, ‖U x v‖ = ‖v‖) ∧
      (∀ a b x v, U (act a b x) v = ((a⁻¹*b).val : ℂ) • U x v) ∧
      ∀ a b x v, (U (act a b x)).symm v = ((b⁻¹*a).val : ℂ) • (U x).symm v := by
  obtain ⟨T, hc, hi, he, he'⟩ := linear_frame hf
  let U (x : X) : E P ≃ E P := {
    toFun := radial (T x)
    invFun := radial (T x).symm
    left_inv := radial_symm (T x)
    right_inv := radial_symm (T x).symm
  }
  refine ⟨U, continuous_radial (T := T) hc,
    continuous_radial (T := fun x => (T x).symm) hi,
    fun x v => norm_radial (T x) v, ?_, ?_⟩
  · intro a b x v
    exact radial_smul (norm_scalar (a⁻¹*b)) (he a b x) v
  · intro a b x v
    exact radial_smul (norm_scalar (b⁻¹*a)) (he' a b x) v

#print axioms linear_frame
#print axioms frame

end GrossCrossings.Directional.LensRadialFrame42
