import GrossCrossings.Directional.LensFlag37
import GrossCrossings.Directional.LensChart37

/-! # A frame on the high-dimensional band of a product

The closed interval of face dimensions from 2P - 1 through 2P + 2c - 1
has 2c + 1 possible dimensions. It embeds in the half-open interval of
length 2(c + 1) used to construct the difference map.
-/

noncomputable section
namespace GrossCrossings.Directional.LensBand37

open LensSphere31 LensSkeleton36 LensFlag37 LensThreshold37

variable {p : ℕ} [NeZero p] {X Y I J : Type*} [Fintype I] [Fintype J]

/-- The high band, including both endpoint dimensions. -/
def high (P c : ℕ) (x : X → I → ℝ) (y : Y → J → ℝ) : Set (X × Y) :=
  {z | 2 * P - 1 ≤ faceDim (x z.1) + faceDim (y z.2) ∧
    faceDim (x z.1) + faceDim (y z.2) ≤ 2 * P + 2 * c - 1}

theorem high_subset (P c : ℕ) (x : X → I → ℝ) (y : Y → J → ℝ) :
    high P c x y ⊆ band (2 * P - 1) (1 + c) x y := by
  rintro z ⟨h₁, h₂⟩
  exact ⟨h₁, by omega⟩

/-- The restriction of the two coordinate actions to the high band. -/
def highAct (P c : ℕ) (ax : C p → X → X) (ay : C p → Y → Y)
    (σ : C p →* Equiv.Perm I) (τ : C p →* Equiv.Perm J)
    (x : X → I → ℝ) (y : Y → J → ℝ)
    (hex : ∀ a u, x (ax a u) = x u ∘ (σ a).symm)
    (hey : ∀ b v, y (ay b v) = y v ∘ (τ b).symm)
    (a b : C p) (z : high P c x y) : high P c x y :=
  ⟨(ax a z.val.1, ay b z.val.2), by
    have h : faceDim (x (ax a z.val.1)) = faceDim (x z.val.1) := by
      rw [hex, faceDim, support_equiv, Finset.card_map, faceDim]
    have k : faceDim (y (ay b z.val.2)) = faceDim (y z.val.2) := by
      rw [hey, faceDim, support_equiv, Finset.card_map, faceDim]
    simpa only [high, Set.mem_ofPred_eq, h, k] using z.property⟩

variable [TopologicalSpace X] [TopologicalSpace Y] [DecidableEq I] [DecidableEq J]

/-- The rank-P frame on the high band has jointly continuous forward and
inverse evaluation maps, transforming by opposite characters. -/
theorem frame (hp : p.Prime) (ho : Odd p) (k : ℕ)
    (ax : C p → X → X) (ay : C p → Y → Y)
    (σ : C p →* Equiv.Perm I) (τ : C p →* Equiv.Perm J)
    (x : X → I → ℝ) (y : Y → J → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hex : ∀ a u, x (ax a u) = x u ∘ (σ a).symm)
    (hey : ∀ b v, y (ay b v) = y v ∘ (τ b).symm)
    (hnx : ∀ u, (support (x u)).Nonempty) (hny : ∀ v, (support (y v)).Nonempty)
    (hfx : ∀ a u, (support (x u)).map (σ a).toEmbedding = support (x u) → a = 1)
    (hfy : ∀ b v, (support (y v)).map (τ b).toEmbedding = support (y v) → b = 1) :
    let b := stride p k
    let P := p ^ b
    let c := b * (p - 1)
    LensChart37.Frame (highAct P c ax ay σ τ x y hex hey) P := by
  intro b P c
  obtain ⟨f, hf, he⟩ := on_band (2 * P - 1) (size p k) ax ay σ τ x y hx hy
    hex hey hnx hny hfx hfy
  let i : high P c x y → band (2 * P - 1) (size p k) x y :=
    fun z => ⟨z.val, high_subset P c x y z.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  refine LensChart37.pullback (block hp ho k) (f ∘ i) (hf.comp hi) ?_
  intro u v z
  exact he u v (i z) (i (highAct P c ax ay σ τ x y hex hey u v z)) rfl

#print axioms high_subset
#print axioms frame

end GrossCrossings.Directional.LensBand37
