import GrossCrossings.Directional.LensRep33
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-! # Equivalence of continuous families of character sums -/

namespace GrossCrossings.Directional.LensRep33

open LensSphere31

variable {p : ℕ} [NeZero p] {I J K : Type} {a : I → ℕ} {b : J → ℕ} {c : K → ℕ}

/-- At each parameter use the inverse there to identify the two vector spaces.
The family then takes values in the units of a single operator algebra. -/
private theorem continuous_symm_family [Fintype I] [Fintype J]
    {X : Type*} [TopologicalSpace X] (U : X → ((I → ℂ) ≃ₗ[ℂ] (J → ℂ)))
    (hU : Continuous (fun t : X × (I → ℂ) => U t.1 t.2)) :
    Continuous (fun t : X × (J → ℂ) => (U t.1).symm t.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let R := (U z.1).symm.toContinuousLinearEquiv
  let u : X → ((I → ℂ) →L[ℂ] (I → ℂ))ˣ :=
    fun x => ((U x).toContinuousLinearEquiv.trans R).toUnit
  have hu : Continuous u := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    apply continuous_clm_apply.mpr
    intro v
    exact R.continuous.comp (hU.comp (continuous_id.prodMk (continuous_const (y := v))))
  have hi : Continuous (fun x => Units.val (u x)⁻¹) :=
    Units.continuous_val.comp (continuous_inv.comp hu)
  have hv : Continuous (fun t : X × (J → ℂ) => (U t.1).symm (R.symm (R t.2))) :=
    (hi.comp continuous_fst).clm_apply (R.continuous.comp continuous_snd)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv.continuousAt (x := z)

theorem Rel.symm [Fintype I] [Fintype J] (h : Rel p a b) : Rel p b a := by
  obtain ⟨U, hU, hw⟩ := h
  refine ⟨fun x => (U x).symm, continuous_symm_family U hU, ?_⟩
  intro w x v
  apply (U (w • x)).injective
  rw [LinearEquiv.apply_symm_apply, hw, LinearEquiv.apply_symm_apply]

theorem Rel.trans (h : Rel p a b) (h' : Rel p b c) : Rel p a c := by
  obtain ⟨U, hU, hu⟩ := h
  obtain ⟨V, hV, hv⟩ := h'
  refine ⟨fun x => (U x).trans (V x), hV.comp (continuous_fst.prodMk hU), ?_⟩
  intro w x v
  rw [LinearEquiv.trans_apply, hu, hv, LinearEquiv.trans_apply]

theorem Rel.refl (a : I → ℕ) : Rel p a a :=
  ⟨fun _ => LinearEquiv.refl ℂ (I → ℂ), continuous_snd, fun _ _ _ => rfl⟩

theorem Rel.equiv (e : I ≃ J) (he : ∀ i, a i = b (e i)) : Rel p a b := by
  refine ⟨fun _ => LinearEquiv.funCongrLeft ℂ ℂ e.symm, ?_, ?_⟩
  · exact continuous_pi fun j => (continuous_apply (e.symm j)).comp continuous_snd
  · intro w x v
    funext j
    change (w.val : ℂ) ^ a (e.symm j) * v (e.symm j) =
      (w.val : ℂ) ^ b j * v (e.symm j)
    rw [he, e.apply_symm_apply]

end GrossCrossings.Directional.LensRep33
