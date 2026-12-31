import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.ShrinkingLemma

/-!
# Uniformly separated local labels for a finite cover

Shrink the cover on the compact image before selecting the color. The
selection then depends only on the image point. The label of each closed
piece has a uniform radius of constancy, so discontinuities of the color
selection do not affect separation within a color. The proof works for any
two maps satisfying the shift identities, including maps of period `p`.
-/

namespace GrossCrossings.Directional.LensColors32

open Filter Set
open scoped Topology

private theorem uniform_radius {p : ℕ} {A : Type*} [MetricSpace A] [CompactSpace A]
    (f : A → ZMod p) (hf : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x y < δ → f x = f y := by
  let C : A → Set A := fun x => {y | f y = f x}
  have ho : ∀ x, IsOpen (C x) := by
    intro x
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact (hf y).mono fun _ h => h.trans hy
  have hc : (univ : Set A) ⊆ ⋃ x, C x := fun x _ => mem_iUnion.mpr ⟨x, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  obtain ⟨z, hz⟩ := hball y (mem_univ y)
  have hx : f x = f z := hz (Metric.mem_ball.mpr hxy)
  have hy : f y = f z := hz (Metric.mem_ball_self hδ)
  exact hx.trans hy.symm

/-- Choose a color on the image and a label upstairs. Under each of the two
maps the color is preserved and the label changes by the prescribed step. -/
theorem exists_colors {p r : ℕ} [NeZero p] {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (g h : X → X) (π : X → Y)
    (hg : π ∘ g = π) (hh : π ∘ h = π) (hp : Continuous π)
    (U : Fin r → Set Y) (ho : ∀ i, IsOpen (U i)) (hc : ∀ y, ∃ i, y ∈ U i)
    (label : ∀ i, {x : X // π x ∈ U i} → ZMod p)
    (hl : ∀ i x, ∀ᶠ y in 𝓝 x, label i y = label i x)
    (lg : ∀ i x (hx : π x ∈ U i) (hgx : π (g x) ∈ U i),
      label i ⟨g x, hgx⟩ = label i ⟨x, hx⟩ + 1)
    (lh : ∀ i x (hx : π x ∈ U i) (hhx : π (h x) ∈ U i),
      label i ⟨h x, hhx⟩ = label i ⟨x, hx⟩ - 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (color : X → Fin r) (val : X → ZMod p),
      (∀ x, color (g x) = color x ∧ color (h x) = color x ∧
        val (g x) = val x + 1 ∧ val (h x) = val x - 1) ∧
      (∀ x y, dist x y < ε → color x = color y → val x = val y) := by
  classical
  let : CompactSpace (range π) := isCompact_iff_compactSpace.mp (isCompact_range hp)
  let q : X → range π := fun x => ⟨π x, x, rfl⟩
  have hq : Continuous q := hp.subtype_mk _
  let W : Fin r → Set (range π) := fun i => Subtype.val ⁻¹' U i
  have hwo : ∀ i, IsOpen (W i) := fun i => (ho i).preimage continuous_subtype_val
  have hwc : (⋃ i, W i) = univ := eq_univ_of_forall fun y => mem_iUnion.mpr (hc y)
  obtain ⟨V, hcov, hclosed, hsub⟩ :=
    exists_iUnion_eq_closed_subset hwo (fun _ => Set.toFinite _) hwc
  have hcover : ∀ y : range π, ∃ i, y ∈ V i := by
    intro y
    apply mem_iUnion.mp
    rw [hcov]
    exact mem_univ y
  choose pick hpick using hcover
  let K : Fin r → Set X := fun i => q ⁻¹' V i
  have hK : ∀ i (x : X), x ∈ K i → π x ∈ U i := fun i x hx => hsub i (a := q x) hx
  let incl (i : Fin r) (x : K i) : {x : X // π x ∈ U i} := ⟨x, hK i x x.2⟩
  have hrad : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ x y : K i,
      dist x y < δ → label i (incl i x) = label i (incl i y) := by
    intro i
    let : CompactSpace (K i) := isCompact_iff_compactSpace.mp
      ((hclosed i).preimage hq).isCompact
    have hi : Continuous (incl i) := continuous_subtype_val.subtype_mk _
    exact uniform_radius (label i ∘ incl i) fun x =>
      hi.continuousAt.eventually (hl i (incl i x))
  choose δ hδ hr using hrad
  have lower : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ δ i := by
    by_cases hr : Nonempty (Fin r)
    · obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ j, hδ j, fun i => hj i (Finset.mem_univ i)⟩
    · exact ⟨1, zero_lt_one, fun i => (hr ⟨i⟩).elim⟩
  obtain ⟨ε, hε, hmin⟩ := lower
  let color : X → Fin r := fun x => pick (q x)
  have hk : ∀ x, x ∈ K (color x) := fun x => hpick (q x)
  let val : X → ZMod p := fun x => label (color x) (incl (color x) ⟨x, hk x⟩)
  have hval : ∀ x i, color x = i → ∀ hx : x ∈ K i, val x = label i (incl i ⟨x, hx⟩) := by
    rintro x _ rfl _
    rfl
  refine ⟨ε, hε, color, val, ?_, ?_⟩
  · intro x
    have cg : color (g x) = color x := congrArg pick (Subtype.ext (congrFun hg x))
    have ch : color (h x) = color x := congrArg pick (Subtype.ext (congrFun hh x))
    have kg : g x ∈ K (color x) := cg ▸ hk (g x)
    have kh : h x ∈ K (color x) := ch ▸ hk (h x)
    exact ⟨cg, ch,
      (hval _ _ cg kg).trans (lg _ _ (hK _ _ (hk x)) (hK _ _ kg)),
      (hval _ _ ch kh).trans (lh _ _ (hK _ _ (hk x)) (hK _ _ kh))⟩
  · intro x y hd he
    have ky : y ∈ K (color x) := he.symm ▸ hk y
    exact (hr (color x) ⟨x, hk x⟩ ⟨y, ky⟩ (hd.trans_le (hmin _))).trans
      (hval _ _ he.symm ky).symm

#print axioms exists_colors

end GrossCrossings.Directional.LensColors32
