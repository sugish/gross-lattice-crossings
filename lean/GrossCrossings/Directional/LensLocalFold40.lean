import GrossCrossings.Directional.LensLocalSmash40

/-!
# Folding one slot and permuting slots of a local smash product

Only values on the prescribed sublevel sets enter the hypotheses.
The pointwise statement allows the distinguished slot to vary with the point.
-/

noncomputable section

namespace GrossCrossings.Directional.LensLocalFold40

open LensSphere31 LensNormalize39 LensLocalSmash40

variable {X : Type*} {n t : ℕ} (dim : Fin t → X → ℕ) (m : ℕ)
  (f g : Fin t → X → E n × ℝ)

private theorem add_poles (u : E n × ℝ) : u + (0, -1) + (0, 1) = u := by
  apply Prod.ext <;> simp

/-- Values outside the local domains do not affect the product. -/
theorem congr_at (x : X) (he : ∀ i, dim i x ≤ m → f i x = g i x) :
    prod dim m f x = prod dim m g x := by
  by_cases h : ∀ i, dim i x ≤ m
  · rw [prod_in dim m f x h, prod_in dim m g x h]
    exact congrArg LensSmash40.smash (funext fun i => he i (h i))
  · rw [prod_out dim m f x h, prod_out dim m g x h]

variable (hf : ∀ i x, dim i x ≤ m → normSq (f i x) = 1)
  (hg : ∀ i x, dim i x ≤ m → normSq (g i x) = 1)

include hf hg in
/-- To separate two products, a single separating slot at each active
point suffices. No agreement of the other slots is required. -/
theorem prod_apart (ha : ∀ x, (∀ i, dim i x ≤ m) →
    ∃ i, f i x = (0, -1) ∨ g i x = (0, -1)) (x : X) :
    prod dim m f x = (0, -1) ∨ prod dim m g x = (0, -1) := by
  by_cases h : ∀ i, dim i x ≤ m
  · obtain ⟨i, hi⟩ := ha x h
    exact hi.imp (south dim m f hf i x) (south dim m g hg i x)
  · exact Or.inl (prod_out dim m f x h)

include hf hg in
/-- At a single point, the input `u` folds the two alternatives in slot
`i` and keeps their common value in every other slot. -/
theorem prod_fold_at (u : Fin t → X → E n × ℝ) (x : X) (i : Fin t)
    (ha : dim i x ≤ m → f i x = (0, -1) ∨ g i x = (0, -1))
    (hi : dim i x ≤ m → u i x = f i x + g i x + (0, 1))
    (ho : ∀ j, j ≠ i → dim j x ≤ m → f j x = g j x ∧ u j x = f j x) :
    (prod dim m f x = (0, -1) ∨ prod dim m g x = (0, -1)) ∧
      prod dim m u x = prod dim m f x + prod dim m g x + (0, 1) := by
  by_cases h : dim i x ≤ m
  · rcases ha h with h₁ | h₂
    · have hs := south dim m f hf i x h₁
      refine ⟨Or.inl hs, ?_⟩
      rw [hs, add_comm (0, -1), add_poles]
      apply congr_at
      intro j hj
      by_cases he : j = i
      · subst j
        rw [hi h, h₁, add_comm (0, -1), add_poles]
      · exact (ho j he hj).2.trans (ho j he hj).1
    · have hs := south dim m g hg i x h₂
      refine ⟨Or.inr hs, ?_⟩
      rw [hs, add_poles]
      apply congr_at
      intro j hj
      by_cases he : j = i
      · subst j
        rw [hi h, h₂, add_poles]
      · exact (ho j he hj).2
  · have hout : ¬ ∀ j, dim j x ≤ m := fun h' => h (h' i)
    refine ⟨Or.inl (prod_out dim m f x hout), ?_⟩
    rw [prod_out dim m f x hout, prod_out dim m g x hout, prod_out dim m u x hout, add_poles]

include hf hg in
/-- Global function identity with a fixed distinguished slot. -/
theorem prod_fold (i : Fin t)
    (ha : ∀ x, dim i x ≤ m → f i x = (0, -1) ∨ g i x = (0, -1))
    (ho : ∀ j, j ≠ i → ∀ x, dim j x ≤ m → f j x = g j x) :
    (∀ x, prod dim m f x = (0, -1) ∨ prod dim m g x = (0, -1)) ∧
    prod dim m (Function.update f i (fun x => f i x + g i x + (0, 1))) =
      fun x => prod dim m f x + prod dim m g x + (0, 1) := by
  refine ⟨prod_apart dim m f g hf hg (fun x h => ⟨i, ha x (h i)⟩), ?_⟩
  funext x
  apply (prod_fold_at dim m f g hf hg _ x i (ha x) ?_ ?_).2
  · intro _
    rw [Function.update_self]
  · intro j hj h
    exact ⟨ho j hj x h, by rw [Function.update_of_ne hj]⟩

/-- Permute the local dimensions and inputs in tandem. -/
theorem permute (σ : Equiv.Perm (Fin t)) :
    prod (dim ∘ σ) m (f ∘ σ) =
      fun x => (LensFlatten40.perm n σ (prod dim m f x).1, (prod dim m f x).2) :=
  funext (LensLocalSmash40.permute dim m f σ)

/-- Local agreement with the permuted inputs suffices. -/
theorem permute_of_eq (σ : Equiv.Perm (Fin t)) (dim' : Fin t → X → ℕ)
    (hd : ∀ i x, dim' i x = dim (σ i) x)
    (he : ∀ i x, dim' i x ≤ m → g i x = f (σ i) x) :
    prod dim' m g =
      fun x => (LensFlatten40.perm n σ (prod dim m f x).1, (prod dim m f x).2) := by
  have h : dim' = dim ∘ σ := funext fun i => funext (hd i)
  subst dim'
  rw [← permute]
  exact funext fun x => congr_at _ _ _ _ x (fun i => he i x)

#print axioms congr_at
#print axioms prod_apart
#print axioms prod_fold_at
#print axioms prod_fold
#print axioms permute
#print axioms permute_of_eq

end GrossCrossings.Directional.LensLocalFold40
