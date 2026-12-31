import GrossCrossings.Directional.LensJoinSheet43
import GrossCrossings.Directional.LensFactorLift42

/-! # Sheet selection on the total skeleton of a product of joins

At a point of maximal allowed total dimension neither factor can
increase in dimension nearby, as neither can decrease. Select a branch
by the first sheet. This is invariant under translation in the second
factor and produces separated copies along the first-factor orbit.
-/

noncomputable section

namespace GrossCrossings.Directional.LensProductSheet43

open Filter Topology LensSphere31 LensJoinDim41 LensJoinAction41 LensJoinSheet43
open LensNormalize39

abbrev X (p N k : ℕ) [Fintype (C p)] :=
  {z : J p N × J p N // dim z.1.val + dim z.2.val ≤ k}

variable {p N k n : ℕ} [Fintype (C p)]

def moveLeft (a : C p) (x : X p N k) : X p N k :=
  ⟨(act a x.val.1, x.val.2), by
    change dim (act a x.val.1).val + dim x.val.2.val ≤ k
    rw [LensFactorLift42.dim_act]
    exact x.property⟩

def moveRight (b : C p) (x : X p N k) : X p N k :=
  ⟨(x.val.1, act b x.val.2), by
    change dim x.val.1.val + dim (act b x.val.2).val ≤ k
    rw [LensFactorLift42.dim_act]
    exact x.property⟩

theorem eventually_dims_eq {x : X p N k}
    (hx : dim x.val.1.val + dim x.val.2.val = k) :
    ∀ᶠ y in 𝓝 x, dim y.val.1.val = dim x.val.1.val ∧
      dim y.val.2.val = dim x.val.2.val := by
  have h₁ : Continuous (fun z : X p N k => z.val.1) := continuous_subtype_val.fst
  have h₂ : Continuous (fun z : X p N k => z.val.2) := continuous_subtype_val.snd
  filter_upwards [h₁.continuousAt.eventually (eventually_active_subset x.val.1),
    h₂.continuousAt.eventually (eventually_active_subset x.val.2)] with y h₁' h₂'
  have hL : dim x.val.1.val ≤ dim y.val.1.val := dim_mono h₁'
  have hR : dim x.val.2.val ≤ dim y.val.2.val := dim_mono h₂'
  have hy : dim y.val.1.val + dim y.val.2.val ≤ k := y.property
  omega

theorem eventually_left_sheet_eq {x : X p N k}
    (hx : dim x.val.1.val + dim x.val.2.val = k) :
    ∀ᶠ y in 𝓝 x, sheet y.val.1 = sheet x.val.1 := by
  have hc : Continuous (fun z : X p N k => z.val.1) := continuous_subtype_val.fst
  filter_upwards [eventually_dims_eq hx,
    hc.continuousAt.eventually (eventually_sheet_eq (x := x.val.1) rfl)] with y he hs
  exact hs he.1.le

def selected (T : C p → X p N k × unitInterval → E n × ℝ)
    (z : X p N k × unitInterval) : E n × ℝ :=
  T (sheet z.1.val.1) z

variable (T : C p → X p N k × unitInterval → E n × ℝ)

theorem continuous_selected (hc : ∀ i, Continuous (T i))
    (hl : ∀ i x, dim x.val.1.val + dim x.val.2.val < k → ∀ t, T i (x,t) = (0,-1)) :
    Continuous (selected T) := by
  apply continuous_select (fun z => sheet z.1.val.1) T hc
  rintro ⟨x,t⟩
  rcases x.property.lt_or_eq with hx | hx
  · exact Or.inl fun i j => (hl i x hx t).trans (hl j x hx t).symm
  · have ht : Tendsto (fun z : X p N k × unitInterval => z.1) (𝓝 (x,t)) (𝓝 x) :=
      continuous_fst.continuousAt
    have he : ∀ᶠ y in 𝓝 x, sheet y.val.1 = sheet x.val.1 :=
      eventually_left_sheet_eq (x := x) hx
    exact Or.inr (ht.eventually he)

theorem selected_left
    (hL : ∀ i (a : C p) x t, T i (moveLeft a x,t) = T i (x,t))
    (a : C p) (x : X p N k) (t : unitInterval) :
    selected T (moveLeft a x,t) = T (a * sheet x.val.1) (x,t) := by
  change T (sheet (act a x.val.1)) (moveLeft a x,t) = _
  rw [sheet_act, hL]

theorem selected_right
    (hR : ∀ i (b : C p) x t, T i (moveRight b x,t) = T i (x,t))
    (b : C p) (x : X p N k) (t : unitInterval) :
    selected T (moveRight b x,t) = selected T (x,t) :=
  hR (sheet x.val.1) b x t

theorem sum_selected
    (hL : ∀ i (a : C p) x t, T i (moveLeft a x,t) = T i (x,t))
    (x : X p N k) (t : unitInterval) :
    (0,-1) + ∑ a : C p, (selected T (moveLeft a x,t) - (0,-1)) =
    (0,-1) + ∑ a : C p, (T a (x,t) - (0,-1)) := by
  simp only [selected_left T hL]
  exact congrArg ((0,-1) + ·)
    (Equiv.sum_comp (Equiv.mulRight (sheet x.val.1)) (fun a => T a (x,t) - (0,-1)))

/-- The second action stays invariant throughout the homotopy, while
the first action separates the copies at the terminal time. -/
theorem copies (f : X p N k → E n × ℝ) (T : C p → X p N k × unitInterval → E n × ℝ)
    (hc : ∀ i, Continuous (T i)) (hu : ∀ i z, normSq (T i z) = 1)
    (hL : ∀ i (a : C p) x t, T i (moveLeft a x,t) = T i (x,t))
    (hR : ∀ i (b : C p) x t, T i (moveRight b x,t) = T i (x,t))
    (h0 : ∀ i x, T i (x,0) = f x)
    (hl : ∀ i x, dim x.val.1.val + dim x.val.2.val < k → ∀ t, T i (x,t) = (0,-1))
    (hs : ∀ i j : C p, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) :
    ∃ U : X p N k × unitInterval → E n × ℝ, Continuous U ∧
      (∀ z, normSq (U z) = 1) ∧ (∀ x, U (x,0) = f x) ∧
      (∀ x, dim x.val.1.val + dim x.val.2.val < k → ∀ t, U (x,t) = (0,-1)) ∧
      (∀ b x t, U (moveRight b x,t) = U (x,t)) ∧
      (∀ a b : C p, a ≠ b → ∀ x,
        U (moveLeft a x,1) = (0,-1) ∨ U (moveLeft b x,1) = (0,-1)) ∧
      ∀ x, (0,-1) + ∑ a : C p, (U (moveLeft a x,1) - (0,-1)) =
        (0,-1) + ∑ a : C p, (T a (x,1) - (0,-1)) := by
  refine ⟨selected T, continuous_selected T hc hl, fun z => hu (sheet z.1.val.1) z,
    fun x => h0 (sheet x.val.1) x, fun x hx => hl (sheet x.val.1) x hx,
    selected_right T hR, ?_, fun x => sum_selected T hL x 1⟩
  intro a b hab x
  rw [selected_left T hL, selected_left T hL]
  exact hs _ _ (fun h => hab (mul_right_cancel h)) x

#print axioms eventually_dims_eq
#print axioms eventually_left_sheet_eq
#print axioms continuous_selected
#print axioms selected_left
#print axioms selected_right
#print axioms sum_selected
#print axioms copies

end GrossCrossings.Directional.LensProductSheet43
