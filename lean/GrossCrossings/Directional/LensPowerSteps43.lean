import GrossCrossings.Directional.LensFactorLift42

/-!
# Counting single-factor transfers

One step produces a separated tuple of copies of a given map and a
relative homotopy from their fold to the next map. The number of such
steps is an index in the relation, so that the final height and the
number of transfers are recorded separately.
-/

namespace GrossCrossings.Directional.LensPowerSteps43

open LensSphere31 LensJoinDim41 LensNormalize39 LensFactorLift42

variable {p N m n : ℕ} [Fintype (C p)]

/-- An invariant representative that is south strictly below height k. -/
def Good (k : ℕ) (f : X p N m → E n × ℝ) : Prop :=
  Continuous f ∧ (∀ x, normSq (f x) = 1) ∧
  (∀ (a : C p) x, f (translate a x) = f x) ∧
  ∀ x : X p N m, dim x.val.val < k → f x = (0,-1)

/-- The individual copies and the folded representative are related by
homotopies that fix the s-skeleton at the south pole. -/
def Step (s : ℕ) (f g : X p N m → E n × ℝ) : Prop :=
  ∃ T : C p → X p N m × unitInterval → E n × ℝ,
    (∀ i, Continuous (T i)) ∧ (∀ i z, normSq (T i z) = 1) ∧
    (∀ i (a : C p) x t, T i (translate a x,t) = T i (x,t)) ∧
    (∀ i x, T i (x,0) = f x) ∧
    (∀ i (x : X p N m), dim x.val.val ≤ s → ∀ t, T i (x,t) = (0,-1)) ∧
    (∀ x i j, i ≠ j → T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) ∧
    ∃ L : X p N m × unitInterval → E n × ℝ,
      Continuous L ∧ (∀ z, normSq (L z) = 1) ∧
      (∀ (a : C p) x t, L (translate a x,t) = L (x,t)) ∧
      (∀ x, L (x,0) = (0,-1) + ∑ i, (T i (x,1) - (0,-1))) ∧
      (∀ x, L (x,1) = g x) ∧
      ∀ x : X p N m, dim x.val.val ≤ s → ∀ t, L (x,t) = (0,-1)

/-- Exactly j successive steps, all relative to the same skeleton. -/
def Steps (s : ℕ) : ℕ → (X p N m → E n × ℝ) → (X p N m → E n × ℝ) → Prop
  | 0, f, g => g = f
  | j+1, f, g => ∃ h, Steps s j f h ∧ Step s h g

theorem iterate {s k j : ℕ}
    (step : ∀ k, s+1 < k → k < m → ∀ f : X p N m → E n × ℝ, Good k f →
      ∃ g, Good (k+1) g ∧ Step s f g)
    (hs : s+1 < k) (hk : k ≤ m) (hj : j ≤ m-k)
    {f : X p N m → E n × ℝ} (hf : Good k f) :
    ∃ g, Good (k+j) g ∧ Steps s j f g := by
  induction j with
  | zero => exact ⟨f,hf,rfl⟩
  | succ j ih =>
    obtain ⟨h,hh,hs'⟩ := ih (by omega)
    obtain ⟨g,hg,ht⟩ := step (k+j) (by omega) (by omega) h hh
    exact ⟨g,hg,h,hs',ht⟩

#print axioms iterate

end GrossCrossings.Directional.LensPowerSteps43
