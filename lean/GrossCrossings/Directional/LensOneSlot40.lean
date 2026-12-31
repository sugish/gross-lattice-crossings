import GrossCrossings.Directional.LensLocalData40
import GrossCrossings.Directional.LensLocalSym40

/-!
# Varying one local factor

Only the varying factor needs a homotopy. During that homotopy it is
allowed to leave the south pole one level earlier than the other factors.
The total dimension bound still suffices with cutoff `d + w + 1`.
-/

namespace GrossCrossings.Directional.LensOneSlot40

open LensSphere31 LensPoleClass38 LensNormalize39 LensLocalSmash40 LensLocalPath40
  LensLocalData40 LensLocalSym40

variable {p q n t : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- A homotopy in one slot. No control is required outside its own sublevel. -/
def Moves (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (dim : Z → ℕ) (d w n : ℕ) (f g : Z → E n × ℝ) : Prop :=
  ∃ H : Z × unitInterval → E n × ℝ,
    ContinuousOn H {x | dim x.1 ≤ d + w + 1} ∧
    (∀ a b z s, dim z ≤ d + w + 1 → H (act hs a b z, s) =
      (((a⁻¹ * b).val : ℂ) • (H (z, s)).1, (H (z, s)).2)) ∧
    (∀ z s, dim z ≤ d + w + 1 → normSq (H (z, s)) = 1) ∧
    (∀ z, dim z ≤ d + w + 1 → H (z, 0) = f z) ∧
    (∀ z, dim z ≤ d + w + 1 → H (z, 1) = g z) ∧
    ∀ z s, dim z < d - 1 → H (z, s) = (0, -1)

variable (F G : Sections p q (t * n) Z hs) (dim : Fin t → Z → ℕ) (d w : ℕ)
  (f g : Fin t → Z → E n × ℝ) (i : Fin t)
  (D : Conditions dim (d + w + 1) f (fun _ => d))
  (hd : ∀ a b z j, dim j (act hs a b z) = dim j z)
  (he : ∀ a b z j, dim j z ≤ d + w + 1 →
    f j (act hs a b z) = (((a⁻¹ * b).val : ℂ) • (f j z).1, (f j z).2))
  (hbound : ∀ z, (∑ j, dim j z) ≤ t * d + w)
  (hF : ∀ z, prod dim (d + w + 1) f z = F.val z)
  (hG : ∀ z, prod dim (d + w + 1) g z = G.val z)
  (hrest : ∀ j, j ≠ i → ∀ z, dim j z ≤ d + w + 1 → f j z = g j z)
  (hmove : Moves hs (dim i) d w n (f i) (g i))

include D hd he hbound hF hG hrest hmove

/-- Insert the given homotopy into one factor of the product cylinder. -/
theorem connected : Connected F G := by
  obtain ⟨H, hc, heq, hu, h₀, h₁, hl⟩ := hmove
  let u (j : Fin t) (x : Z × unitInterval) := if j = i then H x else f j x.1
  have Du : Conditions (cylinder dim) (d + w + 1) u (fun j => if j = i then d - 1 else d) := by
    refine ⟨fun j k => (D.hc j k).preimage continuous_fst,
      fun x j => one_budget dim d w i hbound x.1 j, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [u]
        exact hc
      · simp only [u, if_neg hj]
        exact (D.hf j).comp continuous_fst.continuousOn (fun _ hx => hx)
    · intro j x hx
      by_cases hj : j = i
      · subst j
        simp only [u]
        exact hu x.1 x.2 hx
      · simp only [u, if_neg hj]
        exact D.hu j x.1 hx
    · intro j x hx
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl] at hx
        simp only [u]
        exact hl x.1 x.2 hx
      · rw [if_neg hj] at hx
        simp only [u, if_neg hj]
        exact D.hl j x.1 hx
  refine (of_local F G 1 Du (fun a b z _ j => hd a b z j) ?_ ?_
    dim g hG (fun _ _ => rfl) ?_).connected
  · intro a b z s j hz
    by_cases hj : j = i
    · subst j
      simp only [u]
      exact heq a b z s hz
    · simp only [u, if_neg hj]
      exact he a b z j hz
  · intro z
    rw [prod_time_slice]
    have h : prod dim (d + w + 1) (fun j z => u j (z, 0)) = prod dim (d + w + 1) f := by
      apply prod_congr
      intro j x hx
      by_cases hj : j = i
      · subst j
        simp only [u]
        exact h₀ x hx
      · simp only [u, if_neg hj]
    exact (congrFun h z).trans (hF z)
  · intro j z hz
    by_cases hj : j = i
    · subst j
      simp only [u]
      exact h₁ z hz
    · simp only [u, if_neg hj]
      exact hrest j hj z hz

/-- Changing one local representative preserves the class of the product. -/
theorem fixed : ZerothHomotopy.mk F = ZerothHomotopy.mk G :=
  (connected F G dim d w f g i D hd he hbound hF hG hrest hmove).eq

#print axioms connected
#print axioms fixed

end GrossCrossings.Directional.LensOneSlot40
