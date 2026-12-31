import GrossCrossings.Directional.LensRaiseSmall43
import GrossCrossings.Directional.LensSheetCopies43
import GrossCrossings.Directional.LensStitch43
import GrossCrossings.Directional.LensUpstairs43

/-! # A relative nullhomotopy with separated initial orbit values -/

namespace GrossCrossings.Directional.LensBeforeFold43

open LensSphere31 LensNormalize39 LensFactorLift42 LensJoinDim41 LensRaiseSmall43

variable {p N m n s k : ℕ} [Fintype (C p)]

/-- Retrace the sheet selection to the common initial representative,
then contract upstairs. Only the initial slice has to be separated. -/
theorem factor (hs : s+1 < k) (hkm : k < m) (hkN : k+1 < N)
    {f : X p N m → E n × ℝ} (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (hfLow : ∀ x, dim x.val.val < k → f x = (0,-1))
    (T : C p → X p N m × unitInterval → E n × ℝ)
    (hc : ∀ i, Continuous (T i)) (huT : ∀ i z, normSq (T i z) = 1)
    (hi : ∀ i (a : C p) x t, T i (translate a x,t) = T i (x,t))
    (h0 : ∀ i x, T i (x,0) = f x)
    (hl : ∀ i x, dim x.val.val < k → ∀ t, T i (x,t) = (0,-1))
    (hsparse : ∀ i j : C p, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) :
    ∃ H : X p N k × unitInterval → E n × ℝ, Continuous H ∧
      (∀ z, normSq (H z) = 1) ∧
      (∀ a b : C p, a ≠ b → ∀ x,
        H (translate a x,0) = (0,-1) ∨ H (translate b x,0) = (0,-1)) ∧
      (∀ x, (0,-1) + ∑ a : C p, (H (translate a x,0) - (0,-1)) =
        (0,-1) + ∑ a : C p, (T a (incl hkm.le x,1) - (0,-1))) ∧
      (∀ x, H (x,1) = (0,-1)) ∧
      ∀ x, dim x.val.val ≤ s → ∀ t, H (x,t) = (0,-1) := by
  let j (z : X p N k × unitInterval) := (incl hkm.le z.1, z.2)
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  obtain ⟨U, hU, huU, hU0, hUl, hSep, hSum⟩ :=
    LensSheetCopies43.copies (f ∘ incl hkm.le) (fun i => T i ∘ j)
      (fun i => (hc i).comp hj) (fun i z => huT i (j z))
      (fun i a x t => hi i a (incl hkm.le x) t)
      (fun i x => h0 i (incl hkm.le x))
      (fun i x hx => hl i (incl hkm.le x) hx)
      (fun i l hil x => hsparse i l hil (incl hkm.le x))
  obtain ⟨V, hV, huV, hV0, hV1, hVl⟩ :=
    LensUpstairs43.factor hs hkm hkN hf hu hfLow
  let R (z : X p N k × unitInterval) := U (z.1, unitInterval.symm z.2)
  have hR : Continuous R :=
    hU.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  have hRV (x : X p N k) : R (x,1) = V (x,0) := by
    change U (x,unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact (hU0 x).trans (hV0 x).symm
  obtain ⟨H, hH, hH0, hH1, hSlice⟩ :=
    LensStitch43.stitch R V (fun _ => (0,-1)) hR hV continuous_const hRV
      (fun x => (hV1 x).symm)
  have hInit (x : X p N k) : H (x,0) = U (x,1) := by
    rw [hH0]
    exact congrArg (fun t => U (x,t)) unitInterval.symm_zero
  refine ⟨H, hH, ?_, ?_, ?_, hH1, ?_⟩
  · rintro ⟨x,t⟩
    obtain ⟨u, h | h | h⟩ := hSlice t
    · rw [h]
      exact huU (x,unitInterval.symm u)
    · rw [h]
      exact huV (x,u)
    · rw [h]
      simp [normSq]
  · intro a b hab x
    rw [hInit, hInit]
    exact hSep a b hab x
  · intro x
    simp only [hInit]
    exact hSum x
  · intro x hx t
    obtain ⟨u, h | h | h⟩ := hSlice t
    · exact (h x).trans (hUl x (by omega) (unitInterval.symm u))
    · exact (h x).trans (hVl x hx u)
    · exact h x

#print axioms factor

end GrossCrossings.Directional.LensBeforeFold43
