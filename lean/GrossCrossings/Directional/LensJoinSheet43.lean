import GrossCrossings.Directional.LensJoinAction41

/-! # Sheet labels on a finite join

The first active row determines an equivariant sheet label. On each
skeleton the label is locally constant at points of top dimension.
Finitely many continuous branches may therefore be selected by the
label if they agree on the lower skeleton, also in families.
-/

noncomputable section

namespace GrossCrossings.Directional.LensJoinSheet43

open Filter Topology LensSphere31 LensJoinDim41 LensJoinAction41

variable {p N k : ℕ} [Fintype (C p)]

def firstRow (x : J p N) : Fin N :=
  (active x.val).min' (active_nonempty x.property)

theorem firstRow_mem (x : J p N) : firstRow x ∈ active x.val :=
  Finset.min'_mem _ _

theorem firstRow_eq {x y : J p N} (h : active x.val = active y.val) :
    firstRow x = firstRow y := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (h.symm ▸ firstRow_mem y)
  · exact Finset.min'_le _ _ (h ▸ firstRow_mem x)

theorem exists_label (x : J p N) : ∃ g, 0 < x.val (firstRow x) g := by
  by_contra h
  exact (mem_active.mp (firstRow_mem x)).not_ge
    (Finset.sum_nonpos fun g _ => le_of_not_gt fun hg => h ⟨g, hg⟩)

/-- The sheet containing the relative interior of the face of `x`. -/
def sheet (x : J p N) : C p := (exists_label x).choose

theorem sheet_pos (x : J p N) : 0 < x.val (firstRow x) (sheet x) :=
  (exists_label x).choose_spec

theorem sheet_eq {x : J p N} {g : C p} (hg : 0 < x.val (firstRow x) g) :
    sheet x = g :=
  x.property.single _ _ _ (sheet_pos x) hg

theorem sheet_act (a : C p) (x : J p N) : sheet (act a x) = a * sheet x := by
  have h : active (act a x).val = active x.val :=
    active_equiv (Equiv.mulLeft a) (act_apply a x)
  apply sheet_eq
  rw [firstRow_eq h, act_apply]
  exact sheet_pos x

/-- Every active row stays active in a neighborhood of the point. -/
theorem eventually_active_subset (x : J p N) :
    ∀ᶠ y in 𝓝 x, active x.val ⊆ active y.val := by
  have ho : IsOpen (⋂ i ∈ active x.val, {y : J p N | i ∈ active y.val}) :=
    isOpen_biInter_finset (fun i _ => isOpen_active continuous_subtype_val i)
  have hx : x ∈ ⋂ i ∈ active x.val, {y : J p N | i ∈ active y.val} :=
    Set.mem_iInter₂.mpr fun _ hi => hi
  exact (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun _ hy _ hi =>
    Set.mem_iInter₂.mp hy _ hi

theorem eventually_sheet_eq {x : J p N} (hx : dim x.val = k) :
    ∀ᶠ y in 𝓝 x, dim y.val ≤ k → sheet y = sheet x := by
  have hc : Continuous (fun y : J p N => y.val (firstRow x) (sheet x)) :=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  have hp : ∀ᶠ y in 𝓝 x, 0 < y.val (firstRow x) (sheet x) :=
    (isOpen_lt continuous_const hc).mem_nhds (sheet_pos x)
  filter_upwards [eventually_active_subset x, hp] with y hs hy hk
  have he : active x.val = active y.val := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [← dim_add_one y.property, ← dim_add_one x.property, hx]
    exact Nat.succ_le_succ hk
  apply sheet_eq
  rw [firstRow_eq he.symm]
  exact hy

theorem sheet_locally_constant {x : J p N} (hx : dim x.val = k) :
    ∀ᶠ y in 𝓝[{y : J p N | dim y.val ≤ k}] x, sheet y = sheet x :=
  eventually_nhdsWithin_iff.mpr (eventually_sheet_eq hx)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- At a point where every branch agrees, the intersection of finitely
many neighborhoods works regardless of the selected index. -/
theorem continuous_select {ι : Type*} [Finite ι] (s : X → ι) (f : ι → X → Y)
    (hf : ∀ i, Continuous (f i))
    (h : ∀ x, (∀ i j, f i x = f j x) ∨ ∀ᶠ y in 𝓝 x, s y = s x) :
    Continuous (fun x => f (s x) x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases h x with he | hs
  · intro U hU
    have hu : ∀ᶠ y in 𝓝 x, ∀ i, f i y ∈ U := by
      apply eventually_all.mpr
      intro i
      have hi : U ∈ 𝓝 (f i x) := by rw [he i (s x)]; exact hU
      exact (hf i).continuousAt hi
    exact hu.mono fun y hy => hy (s y)
  · exact (hf (s x)).continuousAt.congr (hs.mono fun y hy => by simp only [hy])

/-- The domain may include homotopy parameters via the map `x`. -/
theorem continuous_sheet {x : X → J p N} (hx : Continuous x)
    (hk : ∀ z, dim (x z).val ≤ k) (f : C p → X → Y) (hf : ∀ i, Continuous (f i))
    (hl : ∀ z, dim (x z).val < k → ∀ i j, f i z = f j z) :
    Continuous (fun z => f (sheet (x z)) z) := by
  apply continuous_select (fun z => sheet (x z)) f hf
  intro z
  rcases (hk z).lt_or_eq with hz | hz
  · exact Or.inl (hl z hz)
  · exact Or.inr ((hx.continuousAt.eventually (eventually_sheet_eq hz)).mono
      fun y hy => hy (hk y))

#print axioms sheet_act
#print axioms eventually_sheet_eq
#print axioms sheet_locally_constant
#print axioms continuous_select
#print axioms continuous_sheet

end GrossCrossings.Directional.LensJoinSheet43
