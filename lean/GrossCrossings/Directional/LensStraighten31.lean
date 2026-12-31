import GrossCrossings.Directional.LensTransport31

/-! Continuous transport along finitely many nearby points on the complex unit sphere. -/

namespace GrossCrossings.Directional.LensStraighten31

open GrossCrossings.Directional.LensTransport31

variable {X : Type*} [TopologicalSpace X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Compose the rank-one corrections along a finite chain. The resulting operator
depends on the parameter only through its sampled unit vectors. -/
theorem exists_straighten (f : ℕ → X → S E) (n : ℕ) (hf : ∀ i, Continuous (f i))
    (hd : ∀ i < n, ∀ x, dist (f i x) (f (i + 1) x) < 1) :
    ∃ U : X × E → E, Continuous U ∧
      (∀ x, U (x, (f 0 x : E)) = (f n x : E)) ∧
      (∀ x z (c : ℂ), U (x, c • z) = c • U (x, z)) ∧
      (∀ x z, z ≠ 0 → U (x, z) ≠ 0) ∧
      ∀ x y, (∀ i, f i x = f i y) → ∀ z, U (x, z) = U (y, z) := by
  induction n with
  | zero =>
    exact ⟨Prod.snd, continuous_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ hz => hz, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨U, hU, hstart, hsmul, hne, heq⟩ :=
      ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    refine ⟨fun q => A (f n q.1) (f (n + 1) q.1) (U q), ?_, ?_, ?_, ?_, ?_⟩
    · exact continuous_A_apply ((hf n).comp continuous_fst) ((hf (n + 1)).comp continuous_fst) hU
    · intro x
      simp only [hstart, A_self]
    · intro x z c
      simp only [hsmul, A_smul]
    · intro x z hz
      exact A_ne_zero (hd n (Nat.lt_succ_self n) x) (hne x z hz)
    · intro x y hxy z
      simp only [hxy, heq x y hxy]

#print axioms exists_straighten

end GrossCrossings.Directional.LensStraighten31
