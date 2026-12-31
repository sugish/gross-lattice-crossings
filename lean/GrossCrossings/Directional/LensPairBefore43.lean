import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensProductSheet43
import GrossCrossings.Directional.LensStitch43
import GrossCrossings.Directional.LensCopies43

/-! # The initial cylinder for transfer in the first factor

Reverse the sheet-selected homotopy to recover the original map.
After a stationary interval, follow the supplied nullhomotopy. The
second action remains invariant because each time slice uses one
common branch of this concatenation on the entire product skeleton.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPairBefore43

open LensSphere31 LensNormalize39 LensJoinDim41 LensProductDomain43

variable {p N k n s : ℕ} [Fintype (C p)]

/-- The six conditions on the labelled homotopies are exactly the
first six conclusions of `LensCopies43.exists_copies`. Separation is
asserted at time zero, and the lower subcomplex stays at south. -/
theorem before (hsk : s < k) (f : B p N k → E n × ℝ)
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (hL : ∀ (a : C p) x, f (a • x) = f x) (hR : ∀ b x, f (right b x) = f x)
    (hl : ∀ x, dim x.val.1.val + dim x.val.2.val < k → f x = (0,-1))
    (H : B p N k × unitInterval → E n × ℝ)
    (hH : Continuous H) (hHu : ∀ z, normSq (H z) = 1)
    (hHR : ∀ b x t, H (right b x,t) = H (x,t))
    (hH0 : ∀ x, H (x,0) = f x) (hH1 : ∀ x, H (x,1) = (0,-1))
    (hHl : ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1))
    (T : C p → B p N k × unitInterval → E n × ℝ)
    (hT : ∀ i, Continuous (T i)) (hTu : ∀ i z, normSq (T i z) = 1)
    (hT0 : ∀ i x, T i (x,0) = f x)
    (hTs : ∀ i x, f x = (0,-1) → ∀ t, T i (x,t) = (0,-1))
    (hTe : ∀ i x y, f x = f y → ∀ t, T i (y,t) = T i (x,t))
    (hTd : ∀ i j, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) :
    ∃ D : B p N k × unitInterval → E n × ℝ, Continuous D ∧
      (∀ z, normSq (D z) = 1) ∧
      (∀ b x t, D (right b x,t) = D (x,t)) ∧
      (∀ a b : C p, a ≠ b → ∀ x,
        D (a • x,0) = (0,-1) ∨ D (b • x,0) = (0,-1)) ∧
      (∀ x, (0,-1) + ∑ a : C p, (D (a • x,0) - (0,-1)) =
        (0,-1) + ∑ i : C p, (T i (x,1) - (0,-1))) ∧
      (∀ x, D (x,1) = (0,-1)) ∧
      ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, D (x,t) = (0,-1) := by
  obtain ⟨U,hU,hUu,hU0,hUl,hUR,hUd,hUs⟩ :=
    LensProductSheet43.copies f T hT hTu
      (fun i a x => hTe i x (a • x) (hL a x).symm)
      (fun i b x => hTe i x (right b x) (hR b x).symm)
      hT0 (fun i x hx => hTs i x (hl x hx)) hTd
  let rev (z : B p N k × unitInterval) := (z.1,unitInterval.symm z.2)
  have hr : Continuous rev :=
    continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)
  obtain ⟨D,hD,hd0,hd1,hslice⟩ := LensStitch43.stitch (U ∘ rev) (fun z => f z.1)
    (H ∘ rev) (hU.comp hr) (hf.comp continuous_fst) (hH.comp hr)
    (fun x => by simpa only [Function.comp_apply, rev, unitInterval.symm_one] using hU0 x)
    (fun x => by simpa only [Function.comp_apply, rev, unitInterval.symm_one] using hH0 x)
  have hD0 (x : B p N k) : D (x,0) = U (x,1) := by
    simpa only [Function.comp_apply, rev, unitInterval.symm_zero] using hd0 x
  have hD1 (x : B p N k) : D (x,1) = (0,-1) := by
    rw [hd1]
    simp only [Function.comp_apply, rev, unitInterval.symm_zero, hH1]
  have pieces (t : unitInterval) : ∃ r, (∀ x, D (x,t) = U (x,r)) ∨
      (∀ x, D (x,t) = f x) ∨ (∀ x, D (x,t) = H (x,r)) := by
    obtain ⟨u,he⟩ := hslice t
    exact ⟨unitInterval.symm u, he⟩
  refine ⟨D,hD,?_,?_,?_,?_,hD1,?_⟩
  · rintro ⟨x,t⟩
    obtain ⟨r,he | he | he⟩ := pieces t
    · rw [he, hUu]
    · rw [he, hu]
    · rw [he, hHu]
  · intro b x t
    obtain ⟨r,he | he | he⟩ := pieces t
    · rw [he, he]
      exact hUR b x r
    · rw [he, he, hR]
    · rw [he, he, hHR]
  · intro a b hab x
    rw [hD0, hD0]
    exact hUd a b hab x
  · intro x
    simp only [hD0]
    exact hUs x
  · intro x hx t
    have hk := lt_of_le_of_lt hx hsk
    obtain ⟨r,he | he | he⟩ := pieces t
    · exact (he x).trans (hUl x hk r)
    · exact (he x).trans (hl x hk)
    · exact (he x).trans (hHl x hx r)

#print axioms before

end GrossCrossings.Directional.LensPairBefore43
