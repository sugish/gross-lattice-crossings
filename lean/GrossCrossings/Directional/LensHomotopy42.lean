import GrossCrossings.Directional.LensAverage42
import GrossCrossings.Directional.LensUnion42
import GrossCrossings.Directional.LensDelay42
import GrossCrossings.Directional.LensClock42
import GrossCrossings.Directional.LensClockOrbit42

/-!
# Relative extension for invariant scalar representatives

The group action on the target is trivial. A vector-valued extension
could vanish away from the prescribed cylinder. Stop time on the
projection of its zero set before normalizing. No global sphere
retraction or equivariant triangulation is assumed.
-/

namespace GrossCrossings.Directional.LensHomotopy42

open LensSphere31 LensNormalize39 LensUnion42 LensDelay42

variable {X G : Type} [TopologicalSpace X] [NormalSpace X] [NormalSpace (X × unitInterval)]
  [Group G] [Fintype G] [MulAction G X] [ContinuousConstSMul G X] {k : ℕ}

/-- Extend a homotopy prescribed on a closed invariant subspace,
keeping its whole trace there and the initial map everywhere. -/
theorem extend {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    {f : X → E k × ℝ} {H : X × unitInterval → E k × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (g : G) x, f (g • x) = f x)
    (hh : ContinuousOn H {z | z.1 ∈ A})
    (hv : ∀ x ∈ A, ∀ t, normSq (H (x,t)) = 1)
    (hg : ∀ (g : G) x, x ∈ A → ∀ t, H (g • x,t) = H (x,t))
    (h0 : ∀ x ∈ A, H (x,0) = f x) :
    ∃ K : X × unitInterval → E k × ℝ, Continuous K ∧ (∀ z, normSq (K z) = 1) ∧
      (∀ (g : G) x t, K (g • x,t) = K (x,t)) ∧ (∀ x, K (x,0) = f x) ∧
      ∀ x ∈ A, ∀ t, K (x,t) = H (x,t) := by
  have hD : ∀ g : G, ∀ z : X × unitInterval, z ∈ base A → (g • z.1,z.2) ∈ base A :=
    fun g z hz => Or.imp (hi g z.1) id hz
  have hp : ∀ g : G, ∀ z : X × unitInterval, z ∈ base A →
      paste f H (g • z.1,z.2) = paste f H z := by
    rintro g ⟨x,t⟩ hx
    rcases (show x ∈ A ∨ t = 0 from hx) with h | rfl
    · rw [paste_mem h0 (hi g x h),paste_mem h0 h,hg g x h]
    · rw [paste_zero,paste_zero,he]
  obtain ⟨F,hF,hgF,hpF⟩ := LensAverage42.extend (closed_base ha) hD (paste f H)
    (continuous_paste ha hf hh h0) hp
  have F0 (x : X) : F (x,0) = f x := (hpF (x,0) (Or.inr rfl)).trans (paste_zero _ _ _)
  have FA (x : X) (hx : x ∈ A) (t : unitInterval) : F (x,t) = H (x,t) :=
    (hpF (x,t) (Or.inl hx)).trans (paste_mem h0 hx _)
  have u0 (x : X) : normSq (F (x,0)) = 1 := (congrArg normSq (F0 x)).trans (hu x)
  have uA (x : X) (hx : x ∈ A) (t : unitInterval) : normSq (F (x,t)) = 1 :=
    (congrArg normSq (FA x hx t)).trans (hv x hx t)
  have hne : ∀ x ∈ A, ∀ t, F (x,t) ≠ 0 := by
    intro x hx t hz
    have h := uA x hx t
    simp [hz,normSq] at h
  obtain ⟨u,hc,ho,hz⟩ := LensClock42.clock ha F hF hne
  obtain ⟨v,hw,he',ho',hz'⟩ := LensClockOrbit42.invariant G u hc
  have hzv : ∀ x t, F (x,t) = 0 → v x = 0 := fun x t h => hz' x (hz x t h)
  refine ⟨delay F v, continuous_delay hF hw u0 hzv, unit_delay u0 hzv, ?_,
    fun x => (delay_zero u0 v x).trans (F0 x), ?_⟩
  · intro g x t
    simp only [delay, he', hgF]
  · intro x hx t
    exact (delay_eq (ho' x fun g => ho _ (hi g x hx)) (uA x hx t)).trans (FA x hx t)

#print axioms extend
end GrossCrossings.Directional.LensHomotopy42
