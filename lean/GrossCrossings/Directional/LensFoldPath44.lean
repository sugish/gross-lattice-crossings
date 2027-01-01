import GrossCrossings.Directional.LensBased44

/-! # Folding two disjoint families relative to the lower skeleton

With the south pole as origin, the sum agrees at every point with one
of the two families. In particular it remains sphere-valued.
-/

namespace GrossCrossings.Directional.LensFoldPath44

open LensSphere31 LensNormalize39 LensJoinDim41 LensProductDomain43 LensBased44

variable {p N m n s : ℕ} [Fintype (C p)]

private theorem add_south (v : E n × ℝ) : v + (0,-1) + (0,1) = v := by
  have hn : ((0 : E n),(-1 : ℝ)) = -((0 : E n),(1 : ℝ)) := by simp
  rw [hn, add_assoc, neg_add_cancel, add_zero]

theorem relate (F G : Rep p N m n s) (H J : B p N m × unitInterval → E n × ℝ)
    (hsep : ∀ z, H z = (0,-1) ∨ J z = (0,-1))
    (hcH : Continuous H) (hcJ : Continuous J)
    (huH : ∀ z, normSq (H z) = 1) (huJ : ∀ z, normSq (J z) = 1)
    (hLH : ∀ (b : C p) (x : B p N m) t, H (b • x,t) = H (x,t))
    (hLJ : ∀ (b : C p) (x : B p N m) t, J (b • x,t) = J (x,t))
    (hRH : ∀ (b : C p) x t, H (right b x,t) = H (x,t))
    (hRJ : ∀ (b : C p) x t, J (right b x,t) = J (x,t))
    (hlowH : ∀ x : B p N m, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1))
    (hlowJ : ∀ x : B p N m, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, J (x,t) = (0,-1))
    (h₀ : ∀ x, H (x,0) + J (x,0) + (0,1) = F.val x)
    (h₁ : ∀ x, H (x,1) + J (x,1) + (0,1) = G.val x) : Rel F G := by
  refine ⟨fun z => H z + J z + (0,1), (hcH.add hcJ).add continuous_const,
    ?_, ?_, ?_, h₀, h₁, ?_⟩
  · intro z
    change normSq (H z + J z + (0,1)) = 1
    rcases hsep z with hz | hz
    · rw [hz, add_comm _ (J z), add_south]
      exact huJ z
    · rw [hz, add_south]
      exact huH z
  · intro b x t
    simp only [hLH b x t, hLJ b x t]
  · intro b x t
    simp only [hRH b x t, hRJ b x t]
  · intro x hx t
    simp only [hlowJ x hx t, add_south, hlowH x hx t]

#print axioms relate

end GrossCrossings.Directional.LensFoldPath44
