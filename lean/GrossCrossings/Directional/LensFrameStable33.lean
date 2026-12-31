import GrossCrossings.Directional.LensRep33
import GrossCrossings.Directional.LensCancel32

/-!
# From a stabilized character relation to a frame

Number the scalar characters first and the auxiliary trivial characters
last. Simultaneous reindexing of both sides then puts the relation in
the coordinate order required for cancellation.
-/

namespace GrossCrossings.Directional.LensFrameStable33

open LensRep33 LensSphere31

/-- A relation after adding the same finite family of trivial characters
on both sides yields an actual frame in complex dimension `p`. -/
theorem hasFrame {p : ℕ} [NeZero p] {J : Type} [Fintype J]
    (h : Rel p (Sum.elim (fun _ : Fin p => 0) (fun _ : J => 0))
      (Sum.elim (fun _ : Fin p => 1) (fun _ : J => 0))) : LensProfile31.HasFrame p := by
  apply LensCancel32.frame (Nat.le_add_right p (Fintype.card J))
  obtain ⟨U, hU, he⟩ := h
  let e : (Fin p ⊕ J) ≃ Fin (p + Fintype.card J) :=
    (Equiv.sumCongr (Equiv.refl (Fin p)) (Fintype.equivFin J)).trans finSumFinEquiv
  let A := LinearEquiv.funCongrLeft ℂ ℂ e
  have hA : Continuous A := continuous_pi fun i => continuous_apply (e i)
  have hB : Continuous A.symm := continuous_pi fun i => continuous_apply (e.symm i)
  refine ⟨fun x => (A.trans (U x)).trans A.symm,
    hB.comp (hU.comp (continuous_fst.prodMk (hA.comp continuous_snd))), ?_⟩
  intro a x v i
  have htriv : act (Sum.elim (fun _ : Fin p => 0) (fun _ : J => 0)) (a.val : ℂ) (A v) =
      A v := by
    funext j
    cases j <;> simp [act]
  have hscalar := he a x (A v)
  rw [htriv] at hscalar
  change U (a • x) (A v) (e.symm i) =
    if i.val < p then (a.val : ℂ) * U x (A v) (e.symm i) else U x (A v) (e.symm i)
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply, hscalar]
  cases j with
  | inl j => simp [act, e, j.isLt]
  | inr j => simp [act, e]

#print axioms hasFrame

end GrossCrossings.Directional.LensFrameStable33
