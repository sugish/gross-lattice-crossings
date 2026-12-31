import GrossCrossings.Directional.LensEmbed30
import GrossCrossings.Directional.LensMotionColorLift30
import GrossCrossings.Directional.LensObstruction30
import GrossCrossings.Directional.LensUpper30

/-!
# A counterexample to strict increase in Minowa, Problem 7.2

Here L n denotes the quotient of the sphere in ℂⁿ by scalar cube roots
of unity. The parameter of L is the complex dimension, so L 2 and L 3
are the lens spaces of real dimensions three and five, respectively.
TC is reduced, and is defined by actual sections of the endpoint map.
-/
namespace GrossCrossings.Directional.LensMinowa30
open LensSphere30 LensTC30 LensEmbed30

theorem no_five {n : ℕ} (f : S 2 → S n) (hf : Continuous f)
    (he : ∀ (c : C) x, f (c • x) = c • f x) :
    ¬ Cover (L n) 5 := by
  intro hc
  obtain ⟨_,heps,col,val,ha,hs⟩ := LensMotionColorLift30.from_cover_lift f hf he hc
  exact LensObstruction30.obstruction heps col val ha hs

private theorem exact_of_covers {Y : Type} [TopologicalSpace Y]
    (hl : ¬ Cover Y 5) (hu : Cover Y 6) : tc Y = 5 := by
  have h : (↑(4 : ℕ) : ℕ∞) < tc Y := lt_of_not_ge fun h => hl (tc_le_iff.mp h)
  have h' := ENat.natCast_add_one_le_iff.mpr h
  have h'' := (tc_le_iff (X := Y) (n := 5)).mpr hu
  exact le_antisymm (by simpa using h'') (by norm_num at h' ⊢; exact h')

/-- Both spaces need exactly six open sets with continuous motion planners. -/
theorem plateau :
    tc (L 2) = 5 ∧ tc (L 3) = 5 := by
  constructor
  · exact exact_of_covers (no_five id continuous_id (fun _ _ => rfl))
      (LensUpper30.six_of_map embed continuous_embed embed_smul embed_neg)
  · exact exact_of_covers (no_five embed continuous_embed embed_smul) LensUpper30.six

/-- The fixed odd prime is three and the failing step is m = 2. -/
theorem counterexample :
    ¬ (∀ m : ℕ, 1 ≤ m → tc (L m) < tc (L (m + 1))) := by
  intro h
  exact (ne_of_lt (h 2 (by decide))) (plateau.1.trans plateau.2.symm)

#print axioms plateau
#print axioms counterexample

end GrossCrossings.Directional.LensMinowa30
