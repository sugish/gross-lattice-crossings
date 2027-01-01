import GrossCrossings.Directional.LensBinary44
import GrossCrossings.Directional.LensPairTop44

/-! # Transfer branches as relative representatives

Each endpoint is related to the input relative to the lower skeleton.
The folded representative is the initial slice of the contraction.
-/

namespace GrossCrossings.Directional.LensPairFoldClass44

open LensSphere31 LensNormalize39 LensProductDomain43 LensJoinDim41 LensBased44 LensBinary44

variable {p N k n s : ℕ} [Fintype (C p)]

theorem branch (hsk : s < k) (hd : k+3 < 4*n) (f : Rep p N k n s)
    (hl : ∀ x, dim x.val.1.val + dim x.val.2.val < k → f.val x ≠ (0,1))
    (H : B p N k × unitInterval → E n × ℝ)
    (hH : Continuous H) (hHu : ∀ z, normSq (H z) = 1)
    (hHR : ∀ b x t, H (right b x,t) = H (x,t))
    (hH0 : ∀ x, H (x,0) = f.val x) (hH1 : ∀ x, H (x,1) = (0,-1))
    (hHl : ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1)) :
    ∃ F : C p → Rep p N k n s, (∀ i, Rel f (F i)) ∧
      (∀ i j, i ≠ j → Apart (F i) (F j)) ∧
      ∃ u : Rep p N k n s, (∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) ∧
        Rel u (base p N k n s) := by
  obtain ⟨T,hT,huT,hTl,hTr,hT0,hTs,hTd,L,hL,huL,hLl,hLr,hL0,hL1,hLs⟩ :=
    LensPairTop44.transfer hsk hd f.val f.cont f.unit f.left f.rightInv hl
      H hH hHu hHR hH0 hH1 hHl
  let F (i : C p) : Rep p N k n s :=
    { val := fun x => T i (x,1)
      cont := (hT i).comp (continuous_id.prodMk continuous_const)
      unit := fun x => huT i (x,1)
      left := fun a x => hTl i a x 1
      rightInv := fun b x => hTr i b x 1
      low := fun x hx => hTs i x (f.low x hx) 1 }
  let u : Rep p N k n s :=
    { val := fun x => L (x,0)
      cont := hL.comp (continuous_id.prodMk continuous_const)
      unit := fun x => huL (x,0)
      left := fun a x => hLl a x 0
      rightInv := fun b x => hLr b x 0
      low := fun x hx => hLs x hx 0 }
  exact ⟨F,fun i => ⟨T i,hT i,huT i,hTl i,hTr i,hT0 i,fun _ => rfl,
      fun x hx => hTs i x (f.low x hx)⟩,
    hTd,u,hL0,⟨L,hL,huL,hLl,hLr,fun _ => rfl,hL1,hLs⟩⟩

#print axioms branch

end GrossCrossings.Directional.LensPairFoldClass44
