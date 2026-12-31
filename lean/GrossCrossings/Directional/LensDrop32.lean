import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Removing the last coordinate of a linear automorphism

If the last coordinate line is preserved, its contribution vanishes
after projection onto the other coordinates. A lift of any prescribed
image therefore supplies a preimage for the smaller block.
-/

namespace GrossCrossings.Directional.LensDrop32

noncomputable section

variable {k : ℕ}

private def pad : (Fin k → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun v := Fin.snoc v (0 : ℂ)
  map_add' v w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem pad_castSucc (v : Fin k → ℂ) (i : Fin k) : pad v i.castSucc = v i := by
  simp [pad]

private theorem pad_last (v : Fin k → ℂ) : pad v (Fin.last k) = 0 := by
  simp [pad]

private def block (A : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ)) :
    (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun v i := A (pad v) i.castSucc
  map_add' v w := by
    funext i
    simp
  map_smul' a v := by
    funext i
    simp

private theorem block_surjective (A : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ))
    (h : ∀ i : Fin k, A (Pi.single (Fin.last k) 1) i.castSucc = 0) :
    Function.Surjective (block A) := by
  intro y
  obtain ⟨w, hw⟩ := A.surjective (pad y)
  let v : Fin k → ℂ := fun j => w j.castSucc
  have he : pad v + w (Fin.last k) • Pi.single (Fin.last k) (1 : ℂ) = w := by
    funext t
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simp [pad_last]
    · simp [pad_castSucc, Fin.castSucc_ne_last, v]
  refine ⟨v, ?_⟩
  funext i
  change A (pad v) i.castSucc = y i
  have ht := congrFun ((congrArg A he).trans hw) i.castSucc
  simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h i, smul_zero,
    add_zero, pad_castSucc] using ht

/-- Delete the last row and column when the last coordinate line is preserved. -/
def drop {k : ℕ} (A : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ))
    (h : ∀ i : Fin k, A (Pi.single (Fin.last k) 1) i.castSucc = 0) :
    (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) :=
  LinearEquiv.ofBijective (block A)
    ⟨LinearMap.injective_iff_surjective.mpr (block_surjective A h), block_surjective A h⟩

theorem drop_apply {k : ℕ} (A : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ))
    (h : ∀ i : Fin k, A (Pi.single (Fin.last k) 1) i.castSucc = 0)
    (v : Fin k → ℂ) (i : Fin k) :
    drop A h v i = A (Fin.snoc v (0 : ℂ)) i.castSucc := rfl

end

#print axioms drop
#print axioms drop_apply

end GrossCrossings.Directional.LensDrop32
