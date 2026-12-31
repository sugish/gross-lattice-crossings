import GrossCrossings.Directional.LensFactorLift42

/-! # Raising the dimension on which a representative is south -/

namespace GrossCrossings.Directional.LensFactorRaise42

open LensSphere31 LensNormalize39 LensFactorLift42

variable {p N m k s r : ℕ} [Fintype (C p)]

/-- An invariant nullhomotopy on the `r`-skeleton relative to the
`s`-skeleton yields a global representative that is south through
dimension `r`. The global homotopy stays south through dimension `s`. -/
theorem raise (hsr : s ≤ r)
    {f : X p N m → E k × ℝ} {H : X p N m × unitInterval → E k × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (a : C p) x, f (translate a x) = f x)
    (hh : ContinuousOn H {z | z.1 ∈ A r})
    (hv : ∀ x ∈ A r, ∀ t, normSq (H (x,t)) = 1)
    (hg : ∀ (a : C p) x, x ∈ A r → ∀ t, H (translate a x,t) = H (x,t))
    (h0 : ∀ x ∈ A r, H (x,0) = f x)
    (h1 : ∀ x ∈ A r, H (x,1) = (0,-1))
    (hrel : ∀ x ∈ A s, ∀ t, H (x,t) = (0,-1)) :
    ∃ g : X p N m → E k × ℝ, Continuous g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ (a : C p) x, g (translate a x) = g x) ∧ (∀ x ∈ A r, g x = (0,-1)) ∧
      ∃ K : X p N m × unitInterval → E k × ℝ, Continuous K ∧ (∀ z, normSq (K z) = 1) ∧
        (∀ (a : C p) x t, K (translate a x,t) = K (x,t)) ∧
        (∀ x, K (x,0) = f x) ∧ (∀ x, K (x,1) = g x) ∧
        ∀ x ∈ A s, ∀ t, K (x,t) = (0,-1) := by
  obtain ⟨K, hK, hKu, hKe, hK0, hKA⟩ :=
    LensFactorLift42.extend r hf hu he hh hv hg h0
  refine ⟨fun x => K (x,1), hK.comp (continuous_id.prodMk continuous_const),
    fun x => hKu (x,1), fun a x => hKe a x 1,
    fun x hx => (hKA x hx 1).trans (h1 x hx), K, hK, hKu, hKe, hK0, fun _ => rfl, ?_⟩
  intro x hx t
  have hxr : x ∈ A r := Nat.le_trans hx hsr
  exact (hKA x hxr t).trans (hrel x hx t)

#print axioms raise

end GrossCrossings.Directional.LensFactorRaise42
