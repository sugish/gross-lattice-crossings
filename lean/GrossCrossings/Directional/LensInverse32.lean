import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-! # Continuous inversion of a parameterized complex frame -/

namespace GrossCrossings.Directional.LensInverse32

open LensSphere31

/-- In finite dimension, joint continuity of a family of linear isomorphisms
implies joint continuity of the inverse family. -/
theorem continuous_inverse {X : Type*} [TopologicalSpace X] {k : ℕ}
    (ρ : X → ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)))
    (hρ : Continuous (fun z : X × (Fin k → ℂ) => ρ z.1 z.2)) :
    Continuous (fun z : X × (Fin k → ℂ) => (ρ z.1).symm z.2) := by
  let V := Fin k → ℂ
  let u : X → (V →L[ℂ] V)ˣ := fun x => (ρ x).toContinuousLinearEquiv.toUnit
  have hu : Continuous u := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    apply continuous_clm_apply.mpr
    intro v
    exact hρ.comp (continuous_id.prodMk (continuous_const (y := v)))
  have hi : Continuous (fun x => Units.val (u x)⁻¹) :=
    Units.continuous_val.comp (continuous_inv.comp hu)
  exact (hi.comp continuous_fst).clm_apply continuous_snd

end GrossCrossings.Directional.LensInverse32
