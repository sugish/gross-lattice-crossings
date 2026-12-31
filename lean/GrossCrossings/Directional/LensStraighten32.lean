import GrossCrossings.Directional.LensTransport31
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Transport along a chain of nearby unit vectors by complex linear equivalences. -/

namespace GrossCrossings.Directional.LensStraighten32

open GrossCrossings.Directional.LensTransport31

variable {X E : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A nearby pair determines a rank-one correction of the identity. -/
private noncomputable def step (u v : S E) (h : dist u v < 1) : E ≃ₗ[ℂ] E :=
  LinearEquiv.ofInjectiveEndo
    { toFun := A u v
      map_add' := by
        intro x y
        rw [A, A, A, inner_add_right, add_smul, add_add_add_comm]
      map_smul' := fun c z => A_smul u v c z }
    (A_injective h)

/-- The linear equivalence carries the first sample to the last and its
evaluation is jointly continuous. Equal sample chains give equal equivalences. -/
theorem exists_straighten (f : ℕ → X → S E) (n : ℕ) (hf : ∀ i, Continuous (f i))
    (hd : ∀ i < n, ∀ x, dist (f i x) (f (i + 1) x) < 1) :
    ∃ U : X → (E ≃ₗ[ℂ] E), Continuous (fun z : X × E => U z.1 z.2) ∧
      (∀ x, U x (f 0 x : E) = (f n x : E)) ∧
      ∀ x y, (∀ i, f i x = f i y) → U x = U y := by
  induction n with
  | zero =>
    exact ⟨fun _ => LinearEquiv.refl ℂ E, continuous_snd, fun _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨U, hU, hstart, heq⟩ := ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    refine ⟨fun x => (U x).trans (step (f n x) (f (n + 1) x)
      (hd n (Nat.lt_succ_self n) x)), ?_, ?_, ?_⟩
    · exact continuous_A_apply ((hf n).comp continuous_fst) ((hf (n + 1)).comp continuous_fst) hU
    · intro x
      change A (f n x) (f (n + 1) x) (U x (f 0 x : E)) = _
      rw [hstart, A_self]
    · intro x y hxy
      apply LinearEquiv.ext
      intro z
      change A (f n x) (f (n + 1) x) (U x z) = A (f n y) (f (n + 1) y) (U y z)
      rw [hxy n, hxy (n + 1), heq x y hxy]

#print axioms exists_straighten

end GrossCrossings.Directional.LensStraighten32
