import GrossCrossings.Directional.LensLocal37
import GrossCrossings.Directional.LensThreshold37
import Mathlib.Data.Fintype.Powerset

/-! # Difference maps from a band of face dimensions

Select one representative of each orbit of the supports that occur.
The character of a transporter to a face is independent of the choice
of transporter whenever the character is trivial on the stabilizer.
The threshold weights then provide the sparse labels for pairing degrees.
-/

noncomputable section
namespace GrossCrossings.Directional.LensFlag37

open LensSphere31 LensThreshold37

/-- Choose an equivariant label by taking one representative per orbit. -/
theorem orbit_labels {G A H : Type*} [Group G] [Group H] [MulAction G A]
    (χ : G →* H) (hfix : ∀ g : G, ∀ x : A, g • x = x → χ g = 1) :
    ∃ L : A → H, ∀ g : G, ∀ x : A, L (g • x) = χ g * L x := by
  let q := Quotient.mk (MulAction.orbitRel G A)
  have hrep : ∀ x : A, ∃ g : G, g • (q x).out = x := by
    intro x
    exact Quotient.exact (Quotient.out_eq (q x)).symm
  choose t ht using hrep
  refine ⟨fun x => χ (t x), ?_⟩
  intro g x
  have hq : q (g • x) = q x := Quotient.sound ⟨g, rfl⟩
  have hy : t (g • x) • (q x).out = g • x := by
    simpa only [hq] using ht (g • x)
  have hs : ((t (g • x))⁻¹ * (g * t x)) • (q x).out = (q x).out := by
    rw [mul_smul, mul_smul, ht, inv_smul_eq_iff]
    exact hy.symm
  have he := hfix _ _ hs
  rw [map_mul, map_inv, map_mul, inv_mul_eq_one] at he
  exact he

variable {p m r : ℕ} [NeZero p] {X I J : Type*} [TopologicalSpace X]
    [Fintype I] [DecidableEq I]

private def ratio (p : ℕ) : (C p × C p) →* C p where
  toFun g := g.1⁻¹ * g.2
  map_one' := by simp
  map_mul' := by
    intro g h
    simp [mul_comm, mul_assoc, mul_left_comm]

/-- For a simplex use support size equal to face dimension plus one.
For two simplices use the disjoint union of the supports and add two.
Only the stabilizers of the supports occurring in the band are tested. -/
theorem difference (act : C p → C p → X → X) (σ : (C p × C p) →* Equiv.Perm I)
    (c : X → I → ℝ) (hc : Continuous c)
    (he : ∀ a b z, c (act a b z) = c z ∘ (σ (a, b)).symm)
    (hne : ∀ z, (support (c z)).Nonempty)
    (hband : ∀ z, r ≤ (support (c z)).card ∧ (support (c z)).card < r + 2 * m)
    (hfix : ∀ a b z, (support (c z)).map (σ (a, b)).toEmbedding = support (c z) → a = b) :
    ∃ f : X → S m, Continuous f ∧ ∀ a b z, f (act a b z) = (a⁻¹ * b) • f z := by
  classical
  let F := Set.range (fun z => support (c z))
  let move (g : C p × C p) (i : F) : F :=
    ⟨i.val.map (σ g).toEmbedding, by
      obtain ⟨z, hz⟩ := i.property
      refine ⟨act g.1 g.2 z, ?_⟩
      change support (c (act g.1 g.2 z)) = _
      rw [he, support_equiv]
      exact congrArg (fun A => Finset.map (σ g).toEmbedding A) hz⟩
  let _ : MulAction (C p × C p) F := {
    smul := move
    one_smul i := by
      apply Subtype.ext
      change i.val.map (σ 1).toEmbedding = i.val
      rw [map_one]
      exact Finset.map_refl
    mul_smul g h i := by
      apply Subtype.ext
      change i.val.map (σ (g * h)).toEmbedding =
        (i.val.map (σ h).toEmbedding).map (σ g).toEmbedding
      rw [map_mul, Finset.map_map]
      rfl
  }
  have hstab : ∀ g : C p × C p, ∀ i : F, g • i = i → ratio p g = 1 := by
    rintro ⟨a, b⟩ i h
    obtain ⟨z, hz⟩ := i.property
    change support (c z) = i.val at hz
    change a⁻¹ * b = 1
    apply inv_mul_eq_one.mpr
    apply hfix a b z
    rw [hz]
    exact congrArg Subtype.val h
  obtain ⟨L, hL⟩ := orbit_labels (ratio p) hstab
  have hb (i : F) : r ≤ i.val.card ∧ i.val.card < r + 2 * m := by
    obtain ⟨z, hz⟩ := i.property
    rw [← hz]
    exact hband z
  let d (i : F) : Fin (2 * m) := ⟨i.val.card - r, by have := hb i; omega⟩
  let w (i : F) (z : X) := weight i.val (c z)
  let τ (a b : C p) : Equiv.Perm F := MulAction.toPerm (a, b)
  refine LensLocal37.difference act τ w d L
    (fun i => (continuous_weight i.val).comp hc) (fun i z => weight_nonneg _ _) ?_ ?_ ?_ ?_ ?_
  · intro z
    exact ⟨⟨support (c z), z, rfl⟩, support_pos _ (hne z)⟩
  · intro z i j hd hi hj
    have h : i.val.card - r = j.val.card - r := congrArg Fin.val hd
    have hi' := hb i
    have hj' := hb j
    exact Subtype.ext (positive_eq_of_card_eq hi hj (by omega))
  · intro a b i z
    change weight (i.val.map (σ (a, b)).toEmbedding) (c (act a b z)) = weight i.val (c z)
    rw [he, weight_equiv]
  · intro a b i
    apply Fin.ext
    change (i.val.map (σ (a, b)).toEmbedding).card - r = i.val.card - r
    rw [Finset.card_map]
  · exact fun a b i => hL (a, b) i

/-- The dimension of the face carrying a nonnegative distribution of mass one. -/
def faceDim (x : I → ℝ) : ℕ := (support x).card - 1

private def sumPerm (σ : C p →* Equiv.Perm I) (τ : C p →* Equiv.Perm J) :
    (C p × C p) →* Equiv.Perm (I ⊕ J) where
  toFun g := Equiv.sumCongr (σ g.1) (τ g.2)
  map_one' := by
    ext i
    cases i <;> simp
  map_mul' := by
    intro g h
    ext i
    cases i <;> simp

variable [Fintype J] [DecidableEq J]

/-- The band of product faces may be parametrized by any space. The two
positive supports are required to be nonempty and have trivial stabilizers.
The hypothesis on dimensions is half open, so it permits exactly 2m degrees. -/
theorem product_difference (act : C p → C p → X → X)
    (σ : C p →* Equiv.Perm I) (τ : C p →* Equiv.Perm J)
    (x : X → I → ℝ) (y : X → J → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hex : ∀ a b z, x (act a b z) = x z ∘ (σ a).symm)
    (hey : ∀ a b z, y (act a b z) = y z ∘ (τ b).symm)
    (hnx : ∀ z, (support (x z)).Nonempty) (hny : ∀ z, (support (y z)).Nonempty)
    (hband : ∀ z, r ≤ faceDim (x z) + faceDim (y z) ∧
      faceDim (x z) + faceDim (y z) < r + 2 * m)
    (hfx : ∀ a z, (support (x z)).map (σ a).toEmbedding = support (x z) → a = 1)
    (hfy : ∀ b z, (support (y z)).map (τ b).toEmbedding = support (y z) → b = 1) :
    ∃ f : X → S m, Continuous f ∧ ∀ a b z, f (act a b z) = (a⁻¹ * b) • f z := by
  let c : X → I ⊕ J → ℝ := fun z => Sum.elim (x z) (y z)
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp hx
    | inr j => exact (continuous_apply j).comp hy
  have he : ∀ a b z, c (act a b z) = c z ∘ (sumPerm σ τ (a, b)).symm := by
    intro a b z
    unfold c
    rw [hex, hey]
    funext i
    cases i <;> rfl
  refine difference (r := r + 2) act (sumPerm σ τ) c hc he ?_ ?_ ?_
  · intro z
    apply Finset.card_pos.mp
    unfold c
    rw [card_support_sum]
    have := Finset.card_pos.mpr (hnx z)
    omega
  · intro z
    unfold c
    rw [card_support_sum]
    have hb := hband z
    unfold faceDim at hb
    have hx' := Finset.card_pos.mpr (hnx z)
    have hy' := Finset.card_pos.mpr (hny z)
    omega
  · intro a b z h
    have hs : support (c (act a b z)) = support (c z) := by
      rw [he, support_equiv, h]
    have h1 : support (x (act a b z)) = support (x z) := by
      ext i
      have hm : Sum.inl i ∈ support (c (act a b z)) ↔ Sum.inl i ∈ support (c z) := by
        rw [hs]
      simpa [c] using hm
    have h2 : support (y (act a b z)) = support (y z) := by
      ext j
      have hm : Sum.inr j ∈ support (c (act a b z)) ↔ Sum.inr j ∈ support (c z) := by
        rw [hs]
      simpa [c] using hm
    rw [hex, support_equiv] at h1
    rw [hey, support_equiv] at h2
    exact (hfx a z h1).trans (hfy b z h2).symm

variable {Y : Type*} [TopologicalSpace Y]

/-- The subspace of the product consisting of the specified product faces. -/
def band (r m : ℕ) (x : X → I → ℝ) (y : Y → J → ℝ) : Set (X × Y) :=
  {z | r ≤ faceDim (x z.1) + faceDim (y z.2) ∧
    faceDim (x z.1) + faceDim (y z.2) < r + 2 * m}

/-- Restrict independent vertex permutations to an actual band of the
product. The equivariance conclusion uses the underlying pair of points,
so it does not depend on how the restriction to the band is implemented. -/
theorem on_band (r m : ℕ) (ax : C p → X → X) (ay : C p → Y → Y)
    (σ : C p →* Equiv.Perm I) (τ : C p →* Equiv.Perm J)
    (x : X → I → ℝ) (y : Y → J → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hex : ∀ a u, x (ax a u) = x u ∘ (σ a).symm)
    (hey : ∀ b v, y (ay b v) = y v ∘ (τ b).symm)
    (hnx : ∀ u, (support (x u)).Nonempty) (hny : ∀ v, (support (y v)).Nonempty)
    (hfx : ∀ a u, (support (x u)).map (σ a).toEmbedding = support (x u) → a = 1)
    (hfy : ∀ b v, (support (y v)).map (τ b).toEmbedding = support (y v) → b = 1) :
    ∃ f : band r m x y → S m, Continuous f ∧
      ∀ (a b : C p) (z z' : band r m x y),
        z'.val = (ax a z.val.1, ay b z.val.2) → f z' = (a⁻¹ * b) • f z := by
  let act (a b : C p) (z : band r m x y) : band r m x y :=
    ⟨(ax a z.val.1, ay b z.val.2), by
      have h : faceDim (x (ax a z.val.1)) = faceDim (x z.val.1) := by
        rw [hex, faceDim, support_equiv, Finset.card_map, faceDim]
      have k : faceDim (y (ay b z.val.2)) = faceDim (y z.val.2) := by
        rw [hey, faceDim, support_equiv, Finset.card_map, faceDim]
      simpa only [band, Set.mem_ofPred_eq, h, k] using z.property⟩
  obtain ⟨f, hf, h⟩ := product_difference (r := r) (m := m) act σ τ
    (fun z => x z.val.1) (fun z => y z.val.2)
    (hx.comp (continuous_fst.comp continuous_subtype_val))
    (hy.comp (continuous_snd.comp continuous_subtype_val))
    (fun a _ z => hex a z.val.1) (fun _ b z => hey b z.val.2)
    (fun z => hnx z.val.1) (fun z => hny z.val.2) (fun z => z.property)
    (fun a z => hfx a z.val.1) (fun b z => hfy b z.val.2)
  refine ⟨f, hf, ?_⟩
  intro a b z z' hz
  have e : z' = act a b z := Subtype.ext hz
  rw [e, h]

#print axioms orbit_labels
#print axioms difference
#print axioms product_difference
#print axioms on_band

end GrossCrossings.Directional.LensFlag37
