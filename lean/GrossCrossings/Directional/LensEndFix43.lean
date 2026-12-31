import GrossCrossings.Directional.LensRetime43

/-! Extract the separated path from a relative deformation. Sparsity is
tested on a single orbit and a single original time, so fixing a prescribed
subset needs no closedness and allows the contributing label to change. -/

namespace GrossCrossings.Directional.LensEndFix43

open LensSphere31 LensNormalize39 LensOrbitFold40 LensRetime43

variable {n : ℕ} {X : Type*} (G : Type*) [Group G] [MulAction G X]
    {F : X × unitInterval → E n × ℝ}
    {H : (X × unitInterval) × unitInterval → E n × ℝ}

/-- An initially sparse orbit at any given time is fixed pointwise throughout. -/
theorem fixed_orbit
    (hfix : ∀ z, F z = (0,-1) ∨ Alone G F z → ∀ u, H (z,u) = F z)
    (x : X) (t : unitInterval)
    (hlocal : ∀ i j : G, i ≠ j → F (i • x,t) = (0,-1) ∨ F (j • x,t) = (0,-1))
    (i : G) (u : unitInterval) : H ((i • x,t),u) = F (i • x,t) := by
  apply hfix
  by_cases hi : F (i • x,t) = (0,-1)
  · exact Or.inl hi
  right
  intro g hg
  have hgi : g * i ≠ i := fun h => hg (mul_right_cancel (h.trans (one_mul i).symm))
  change F (g • (i • x),t) = (0,-1)
  rw [← mul_smul]
  exact (hlocal (g*i) i hgi).resolve_right hi

theorem fixed_all
    (hfix : ∀ z, F z = (0,-1) ∨ Alone G F z → ∀ u, H (z,u) = F z)
    (x : X)
    (hlocal : ∀ t, ∀ i j : G, i ≠ j → F (i • x,t) = (0,-1) ∨ F (j • x,t) = (0,-1))
    (i : G) (t u : unitInterval) : H ((i • x,t),u) = F (i • x,t) :=
  fixed_orbit G hfix x t (hlocal t) i u

theorem fixed_slice
    (hfix : ∀ z, F z = (0,-1) ∨ Alone G F z → ∀ u, H (z,u) = F z)
    {t : unitInterval} (ht : Sparse G (fun x => F (x,t))) (x : X) (u : unitInterval) :
    H ((x,t),u) = F (x,t) := by
  simpa only [one_smul] using fixed_orbit G hfix x t (ht x) 1 u

theorem ends [TopologicalSpace X] (hc : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hfix : ∀ z, F z = (0,-1) ∨ Alone G F z → ∀ u, H (z,u) = F z)
    (hs : ∀ t, Sparse G (fun x => H ((x,t),1)))
    (h0 : Sparse G (fun x => F (x,0))) (h1 : Sparse G (fun x => F (x,1))) :
    Continuous (fun z => H (z,1)) ∧ (∀ z, normSq (H (z,1)) = 1) ∧
    (∀ x, H ((x,0),1) = F (x,0)) ∧ (∀ x, H ((x,1),1) = F (x,1)) ∧
    (∀ z, F z = (0,-1) → H (z,1) = (0,-1)) ∧
    ∀ t, Sparse G (fun x => H ((x,t),1)) :=
  ⟨hc.comp (continuous_id.prodMk continuous_const), fun z => hu (z,1),
    fun x => fixed_slice G hfix h0 x 1, fun x => fixed_slice G hfix h1 x 1,
    fun z hz => (hfix z (.inl hz) 1).trans hz, hs⟩

#print axioms fixed_orbit
#print axioms fixed_all
#print axioms ends

end GrossCrossings.Directional.LensEndFix43
