import GrossCrossings.Directional.LensJoinModel41

/-! # Relative homotopies and wedge representatives on a fixed join

The hypotheses concern a single product of two joins. Pullback along each
output gives the corresponding chart conditions for any number of slots.
-/

namespace GrossCrossings.Directional.LensJoinPaths41

open LensSphere31 LensNormalize39 LensJoinModel41

variable {p N n d w q t : ℕ} [NeZero p] [Fintype (C p)]

/-- Representatives of the same label can be connected equivariantly on
the fixed sublevel, relative to all good points of height below d - 1. -/
def Paths (M : Model p N n d w) : Prop :=
  ∀ a f g, M.rep a f → M.rep a g →
    ∃ H : Pair p N × unitInterval → E n × ℝ,
      ContinuousOn H {z | z.1 ∈ lowSet p N (d+w+1)} ∧
      (∀ u v x y s, x ∈ lowSet p N (d+w+1) → MovesBy u v x y →
        H (y,s) = (((u⁻¹*v).val : ℂ) • (H (x,s)).1, (H (x,s)).2)) ∧
      (∀ x s, x ∈ lowSet p N (d+w+1) → normSq (H (x,s)) = 1) ∧
      (∀ x, x ∈ lowSet p N (d+w+1) → H (x,0) = f x) ∧
      (∀ x, x ∈ lowSet p N (d+w+1) → H (x,1) = g x) ∧
      ∀ x s, Good x → ht x < d - 1 → H (x,s) = (0,-1)

/-- Choose representatives supported on disjoint subsets of the same
sublevel, whose fold represents the sum of the two labels. -/
def Wedges (M : Model p N n d w) : Prop :=
  ∀ a b, ∃ f g k, M.rep a f ∧ M.rep b g ∧ M.rep (a+b) k ∧
    ∀ x ∈ lowSet p N (d+w+1),
      (f x = (0,-1) ∨ g x = (0,-1)) ∧ k x = f x + g x + (0,1)

variable {Z : Set (S q × S q)}
    {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

theorem paths (O : Outputs N t hs) (M : Model p N n d w)
    (h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ t*d+w) (hp : Paths M) :
    (O.chart M h).Paths := by
  intro i a f g hf hg
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨H, hc, he, hu, h₀, h₁, hl⟩ := hp a f' g' hf' hg'
  let φ (z : Z × unitInterval) := (O.atSlot i z.1, z.2)
  have hφ : Continuous φ := ((O.cont i).comp continuous_fst).prodMk continuous_snd
  exact ⟨H ∘ φ,
    hc.comp hφ.continuousOn (fun z hz => ⟨O.good i z.1, hz⟩),
    fun u v z s hz => he u v _ _ s ⟨O.good i z, hz⟩ (O.equiv u v z i),
    fun z s hz => hu _ s ⟨O.good i z, hz⟩,
    fun z hz => h₀ _ ⟨O.good i z, hz⟩,
    fun z hz => h₁ _ ⟨O.good i z, hz⟩,
    fun z s hz => hl _ s (O.good i z) hz⟩

theorem wedges (O : Outputs N t hs) (M : Model p N n d w)
    (h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ t*d+w) (hw : Wedges M) :
    (O.chart M h).Wedges := by
  intro i a b
  obtain ⟨f, g, k, hf, hg, hk, he⟩ := hw a b
  exact ⟨f ∘ O.atSlot i, g ∘ O.atSlot i, k ∘ O.atSlot i,
    ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩, ⟨k, hk, rfl⟩,
    fun z hz => he _ ⟨O.good i z, hz⟩⟩

#print axioms paths
#print axioms wedges

end GrossCrossings.Directional.LensJoinPaths41
