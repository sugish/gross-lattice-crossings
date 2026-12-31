import GrossCrossings.Directional.LensCyclic36
import Mathlib.Algebra.Group.Subgroup.Defs

/-! Raising a filtration through positive-degree cyclic cohomology. -/

namespace GrossCrossings.Directional.LensRaise37

open LensSphere31

/-- At each of the first w+1 stages, every filtered element has a relative
representative. A representative with zero cohomology class maps into the
next stage. The coefficient action may vary from stage to stage. -/
structure Steps (p n w : ℕ) [NeZero p] {A : Type} [AddCommGroup A]
    (F : ℕ → AddSubgroup A) where
  B : Fin (w+1) → Type
  [group : ∀ i, AddCommGroup (B i)]
  coeff : Fin (w+1) → Rep ℤ (C p)
  toA : ∀ i, B i →+ A
  toH : ∀ i, B i →+ groupCohomology (coeff i) (n + i.val)
  lift : ∀ i (x : A), x ∈ F i.val → ∃ b : B i, toA i b = x
  kernel : ∀ i (b : B i), toH i b = 0 → toA i b ∈ F (i.val + 1)

attribute [instance] Steps.group

variable {p n w : ℕ} [NeZero p] {A : Type} [AddCommGroup A] {F : ℕ → AddSubgroup A}

/-- Multiplying a relative representative by the group order kills its
positive-degree cohomology class. -/
theorem Steps.step (D : Steps p n w F) (hn : 0 < n) {i : ℕ} (hi : i ≤ w)
    {x : A} (hx : x ∈ F i) : p • x ∈ F (i + 1) := by
  let j : Fin (w+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨b, hb⟩ := D.lift j x hx
  rw [← hb, ← map_nsmul]
  apply D.kernel j
  rw [map_nsmul]
  exact LensCyclic36.order_smul_eq_zero (Nat.add_pos_left hn _) _

/-- Beyond the final stage, stability under integer multiples suffices. -/
theorem Steps.raised (D : Steps p n w F) (hn : 0 < n) {x : A} (hx : x ∈ F 0) (s : ℕ) :
    (p^s : ℕ) • x ∈ F (min s (w+1)) := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [pow_succ', mul_smul]
    by_cases hs : s ≤ w
    · rw [min_eq_left (by omega : s ≤ w+1)] at ih
      rw [min_eq_left (by omega : s+1 ≤ w+1)]
      exact D.step hn hs ih
    · rw [min_eq_right (by omega : w+1 ≤ s)] at ih
      rw [min_eq_right (by omega : w+1 ≤ s+1)]
      exact (F (w+1)).nsmul_mem ih p

#print axioms Steps.raised

end GrossCrossings.Directional.LensRaise37
