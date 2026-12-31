import GrossCrossings.Directional.LensProfile31
import GrossCrossings.Directional.LensInverse32
import GrossCrossings.Directional.LensColumn32
import GrossCrossings.Directional.LensAlign32
import GrossCrossings.Directional.LensDrop32

/-!
# Cancelling trivial coordinates from a scalar frame

The inverse frame sends the last fixed coordinate to an invariant line.
Its normalized generator is an invariant sphere map. Aligning that generator
with the last basis vector allows us to delete the corresponding row and
column while preserving continuity and the prescribed action.
-/

namespace GrossCrossings.Directional.LensCancel32

open LensSphere31

/-- A frame of rank `n` with scalar action on the first `p` output coordinates
and trivial action on the remaining coordinates. -/
def Stable (p n : ℕ) [NeZero p] : Prop :=
  ∃ ρ : S p → ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)),
    Continuous (fun z : S p × (Fin n → ℂ) => ρ z.1 z.2) ∧
    ∀ (a : C p) x v (i : Fin n),
      ρ (a • x) v i = if i.val < p then (a.val : ℂ) * ρ x v i else ρ x v i

variable {p k : ℕ} [NeZero p]

private theorem continuous_padLast (k : ℕ) :
    Continuous (fun v : Fin k → ℂ => (Fin.snoc v (0 : ℂ) : Fin (k + 1) → ℂ)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact continuous_apply j

/-- Cancel one trivial coordinate while keeping all scalar coordinates. -/
theorem cancel (hk : p ≤ k) (hs : Stable p (k + 1)) : Stable p k := by
  obtain ⟨ρ, hρ, he⟩ := hs
  have hi := LensInverse32.continuous_inverse ρ hρ
  obtain ⟨f, hf, hfi, hzero⟩ := LensColumn32.column hk ρ hi he
  obtain ⟨U, hU, hUi, hlast⟩ := LensAlign32.align hk f hf hfi
  let A := fun x => (U x).trans (ρ x)
  have hA : Continuous (fun z : S p × (Fin (k + 1) → ℂ) => A z.1 z.2) :=
    hρ.comp (continuous_fst.prodMk hU)
  have hcol (x : S p) (i : Fin k) :
      A x (Pi.single (Fin.last k) 1) i.castSucc = 0 := by
    change ρ x (U x (Pi.single (Fin.last k) 1)) i.castSucc = 0
    rw [hlast, hzero]
  refine ⟨fun x => LensDrop32.drop (A x) (hcol x), ?_, ?_⟩
  · apply continuous_pi
    intro i
    simp only [LensDrop32.drop_apply]
    exact (continuous_apply i.castSucc).comp
      (hA.comp (continuous_fst.prodMk ((continuous_padLast k).comp continuous_snd)))
  · intro a x v i
    simp only [LensDrop32.drop_apply, A, LinearEquiv.trans_apply, hUi]
    exact he a x _ i.castSucc

/-- Remove all trivial coordinates, including the case in which none are present. -/
theorem frame (hk : p ≤ k) (hs : Stable p k) : LensProfile31.HasFrame p := by
  have h : Stable p p := by
    induction hk with
    | refl => exact hs
    | step h ih => exact ih (cancel h hs)
  obtain ⟨ρ, hρ, he⟩ := h
  refine ⟨ρ, hρ, LensInverse32.continuous_inverse ρ hρ, ?_⟩
  intro a x v
  funext i
  exact (he a x v i).trans (if_pos i.isLt)

#print axioms cancel
#print axioms frame

end GrossCrossings.Directional.LensCancel32
