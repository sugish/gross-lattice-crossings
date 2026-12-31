import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensShort31
import GrossCrossings.Directional.LensInverse32
import GrossCrossings.Directional.LensAlign32
import GrossCrossings.Directional.LensDrop32

/-!
# Cancellation for a scalar character of arbitrary weight

Allow the rank of the scalar subspace to exceed the complex dimension
of the source sphere. The inverse image of the last fixed coordinate
gives an invariant line even when the scalar character has a kernel.
-/

namespace GrossCrossings.Directional.LensCancel36

open LensSphere31

/-- A rank-`k` frame with weight `t` on its first `P` output coordinates
and trivial action on all remaining coordinates. -/
def Stable (c P t k : ℕ) [NeZero c] : Prop :=
  ∃ ρ : S c → ((Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)),
    Continuous (fun z : S c × (Fin k → ℂ) => ρ z.1 z.2) ∧
    ∀ (a : C c) x v (i : Fin k),
      ρ (a • x) v i = if i.val < P then (a.val : ℂ) ^ t * ρ x v i else ρ x v i

/-- A frame of rank `P` with weight `t`, including continuous inverse evaluation. -/
def Frame (c P t : ℕ) [NeZero c] : Prop :=
  ∃ ρ : S c → ((Fin P → ℂ) ≃ₗ[ℂ] (Fin P → ℂ)),
    Continuous (fun z : S c × (Fin P → ℂ) => ρ z.1 z.2) ∧
    Continuous (fun z : S c × (Fin P → ℂ) => (ρ z.1).symm z.2) ∧
    ∀ (a : C c) x v, ρ (a • x) v = (a.val : ℂ) ^ t • ρ x v

variable {c P t k : ℕ} [NeZero c]

/-- Normalize the inverse image of the last fixed basis vector. -/
theorem column (hpk : P ≤ k)
    (ρ : S c → ((Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ)))
    (hi : Continuous (fun z : S c × (Fin (k + 1) → ℂ) => (ρ z.1).symm z.2))
    (he : ∀ (a : C c) x v (i : Fin (k + 1)), ρ (a • x) v i =
      if i.val < P then (a.val : ℂ) ^ t * ρ x v i else ρ x v i) :
    ∃ f : S c → S (k + 1), Continuous f ∧ (∀ (a : C c) x, f (a • x) = f x) ∧
      ∀ x (i : Fin k), ρ x (WithLp.ofLp (f x : E (k + 1))) i.castSucc = 0 := by
  let e : Fin (k + 1) → ℂ := fun i => if i.val = k then 1 else 0
  have he0 : e ≠ 0 := by
    intro h
    simpa [e] using congrFun h (Fin.last k)
  let z (x : S c) : E (k + 1) := WithLp.toLp 2 ((ρ x).symm e)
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
theorem cancel (hc : c ≤ P) (hk : P ≤ k) (hs : Stable c P t (k + 1)) : Stable c P t k := by
  obtain ⟨ρ, hρ, he⟩ := hs
  have hi := LensInverse32.continuous_inverse ρ hρ
  obtain ⟨f, hf, hfi, hzero⟩ := column (t := t) hk ρ hi he
  obtain ⟨U, hU, hUi, hlast⟩ := LensAlign32.align (hc.trans hk) f hf hfi
  let A := fun x => (U x).trans (ρ x)
  have hA : Continuous (fun z : S c × (Fin (k + 1) → ℂ) => A z.1 z.2) :=
    hρ.comp (continuous_fst.prodMk hU)
  have hcol (x : S c) (i : Fin k) :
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
theorem frame (hc : c ≤ P) (hk : P ≤ k) (hs : Stable c P t k) : Frame c P t := by
  have h : Stable c P t P := by
    induction hk with
    | refl => exact hs
    | step h ih => exact ih (cancel hc h hs)
  obtain ⟨ρ, hρ, he⟩ := h
  refine ⟨ρ, hρ, LensInverse32.continuous_inverse ρ hρ, ?_⟩
  intro a x v
  funext i
  exact (he a x v i).trans (if_pos i.isLt)

#print axioms cancel
#print axioms frame

end GrossCrossings.Directional.LensCancel36
