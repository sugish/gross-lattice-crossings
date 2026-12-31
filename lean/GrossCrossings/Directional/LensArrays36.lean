import GrossCrossings.Directional.LensSphere31
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splitting Euclidean space into equal blocks
-/

namespace GrossCrossings.Directional.LensArrays36

open LensSphere31

/-- The coordinate with offset `i` in block `j` has index `i + p * j`. -/
def blockIndex (p r : ℕ) : Fin r × Fin p ≃ Fin (p * r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r p))

/-- Group adjacent runs of `p` coordinates, allowing either dimension to vanish. -/
noncomputable def blocks (p r : ℕ) : E (p * r) ≃L[ℂ] (Fin r → E p) :=
  let f : E (p * r) ≃ₗ[ℂ] (Fin r → E p) :=
    WithLp.linearEquiv 2 ℂ (Fin (p * r) → ℂ) ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ ℂ (blockIndex p r) ≪≫ₗ
    LinearEquiv.curry _ _ _ _ ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ : Fin r => (WithLp.linearEquiv 2 ℂ (Fin p → ℂ)).symm)
  f.toContinuousLinearEquiv

@[simp] theorem blocks_apply {p r : ℕ} (x : E (p * r)) (j : Fin r) (i : Fin p) :
    blocks p r x j i = x (blockIndex p r (j, i)) := rfl

@[simp] theorem blocks_symm_apply {p r : ℕ} (x : Fin r → E p) (j : Fin r) (i : Fin p) :
    (blocks p r).symm x (blockIndex p r (j, i)) = x j i := by
  rw [← blocks_apply, ContinuousLinearEquiv.apply_symm_apply]

end GrossCrossings.Directional.LensArrays36
