import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Complex.Tietze

/-! # Tietze extensions used in the cellular construction -/

namespace GrossCrossings.Directional.LensTietze37

open LensSphere31

/-- Extend the vector component from a closed subset. -/
theorem extend {X : Type} [TopologicalSpace X] [NormalSpace X] {k : ℕ} {A : Set X}
    (hA : IsClosed A) (f : A → E k) (hf : Continuous f) :
    ∃ g : X → E k, Continuous g ∧ ∀ x : A, g x = f x := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA ⟨f, hf⟩
  exact ⟨g, g.continuous, fun x => DFunLike.congr_fun hg x⟩

/-- Extend the real height component from a closed subset. -/
theorem extendReal {X : Type} [TopologicalSpace X] [NormalSpace X] {A : Set X}
    (hA : IsClosed A) (f : A → ℝ) (hf : Continuous f) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x : A, g x = f x := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA ⟨f, hf⟩
  exact ⟨g, g.continuous, fun x => DFunLike.congr_fun hg x⟩

#print axioms extend
#print axioms extendReal

end GrossCrossings.Directional.LensTietze37
