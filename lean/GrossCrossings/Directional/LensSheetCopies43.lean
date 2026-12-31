import GrossCrossings.Directional.LensJoinSheet43
import GrossCrossings.Directional.LensFactorLift42

/-! # Separated copies upstairs on a single join skeleton

Choose one invariant branch by the sheet of each lifted point. Translating
the point permutes the branches by right multiplication by its sheet.
Thus the orbit sum is the branch sum throughout the homotopy, and the
separated endpoint has at most one non-south value in each orbit.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSheetCopies43

open LensSphere31 LensJoinDim41 LensJoinSheet43 LensFactorLift42 LensNormalize39

variable {p N k n : ℕ} [Fintype (C p)]

def selected (T : C p → X p N k × unitInterval → E n × ℝ)
    (z : X p N k × unitInterval) : E n × ℝ :=
  T (sheet z.1.val) z

variable (T : C p → X p N k × unitInterval → E n × ℝ)

theorem continuous_selected (hc : ∀ i, Continuous (T i))
    (hl : ∀ i x, dim x.val.val < k → ∀ t, T i (x,t) = (0,-1)) :
    Continuous (selected T) := by
  refine continuous_sheet (x := fun z : X p N k × unitInterval => z.1.val)
    (continuous_subtype_val.comp continuous_fst) (fun z => z.1.property) T hc ?_
  rintro ⟨x,t⟩ hx i j
  exact (hl i x hx t).trans (hl j x hx t).symm

theorem selected_translate
    (hi : ∀ i (a : C p) x t, T i (translate a x,t) = T i (x,t))
    (a : C p) (x : X p N k) (t : unitInterval) :
    selected T (translate a x,t) = T (a * sheet x.val) (x,t) := by
  change T (sheet (LensJoinAction41.act a x.val)) (translate a x,t) = _
  rw [sheet_act, hi]

theorem sum_selected
    (hi : ∀ i (a : C p) x t, T i (translate a x,t) = T i (x,t))
    (x : X p N k) (t : unitInterval) :
    (0,-1) + ∑ a : C p, (selected T (translate a x,t) - (0,-1)) =
    (0,-1) + ∑ a : C p, (T a (x,t) - (0,-1)) := by
  simp only [selected_translate T hi]
  exact congrArg ((0,-1) + ·)
    (Equiv.sum_comp (Equiv.mulRight (sheet x.val)) (fun a => T a (x,t) - (0,-1)))

/-- The conditions on the initial map are already implied by the
branch hypotheses at time zero. -/
theorem copies (f : X p N k → E n × ℝ) (T : C p → X p N k × unitInterval → E n × ℝ)
    (hc : ∀ i, Continuous (T i)) (hu : ∀ i z, normSq (T i z) = 1)
    (hi : ∀ i (a : C p) x t, T i (translate a x,t) = T i (x,t))
    (h0 : ∀ i x, T i (x,0) = f x)
    (hl : ∀ i x, dim x.val.val < k → ∀ t, T i (x,t) = (0,-1))
    (hs : ∀ i j : C p, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) :
    ∃ U : X p N k × unitInterval → E n × ℝ, Continuous U ∧
      (∀ z, normSq (U z) = 1) ∧ (∀ x, U (x,0) = f x) ∧
      (∀ x, dim x.val.val < k → ∀ t, U (x,t) = (0,-1)) ∧
      (∀ a b : C p, a ≠ b → ∀ x,
        U (translate a x,1) = (0,-1) ∨ U (translate b x,1) = (0,-1)) ∧
      ∀ x, (0,-1) + ∑ a : C p, (U (translate a x,1) - (0,-1)) =
        (0,-1) + ∑ a : C p, (T a (x,1) - (0,-1)) := by
  refine ⟨selected T, continuous_selected T hc hl, fun z => hu (sheet z.1.val) z,
    fun x => h0 (sheet x.val) x, fun x hx => hl (sheet x.val) x hx,
    ?_, fun x => sum_selected T hi x 1⟩
  intro a b hab x
  rw [selected_translate T hi, selected_translate T hi]
  exact hs _ _ (fun h => hab (mul_right_cancel h)) x

#print axioms continuous_selected
#print axioms selected_translate
#print axioms sum_selected
#print axioms copies

end GrossCrossings.Directional.LensSheetCopies43
