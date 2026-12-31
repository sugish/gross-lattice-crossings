import GrossCrossings.Directional.LensWeightJoin41

/-! # Face dimensions in families of join weights

Only positivity of the total weight in each index enters the definition.
An active index stays active on a neighborhood, so every dimension
sublevel set is closed.
-/

noncomputable section

namespace GrossCrossings.Directional.LensJoinDim41

open LensWeightJoin41

variable {ι G : Type*} [Fintype ι] [Fintype G]

def active (w : ι → G → ℝ) : Finset ι :=
  Finset.univ.filter fun i => 0 < ∑ g, w i g

def dim (w : ι → G → ℝ) : ℕ := (active w).card - 1

variable {w w' : ι → G → ℝ}

@[simp] theorem mem_active {i : ι} : i ∈ active w ↔ 0 < ∑ g, w i g := by
  simp [active]

theorem active_nonempty (hv : Valid w) : (active w).Nonempty := by
  by_contra h
  have hn : ∑ i, ∑ g, w i g ≤ 0 :=
    Finset.sum_nonpos fun i _ => le_of_not_gt fun hi => h ⟨i, mem_active.mpr hi⟩
  rw [hv.sum_one] at hn
  exact zero_lt_one.not_ge hn

theorem dim_add_one (hv : Valid w) : dim w + 1 = (active w).card :=
  Nat.sub_add_cancel (Finset.card_pos.mpr (active_nonempty hv))

theorem active_subset (J : Finset ι) (hz : ∀ i ∉ J, ∀ g, w i g = 0) :
    active w ⊆ J := by
  intro i hi
  by_contra hn
  have h := mem_active.mp hi
  simp [hz i hn] at h

theorem dim_add_one_le (hv : Valid w) (J : Finset ι) (hz : ∀ i ∉ J, ∀ g, w i g = 0) :
    dim w + 1 ≤ J.card := by
  rw [dim_add_one hv]
  exact Finset.card_le_card (active_subset J hz)

theorem dim_mono (h : active w ⊆ active w') : dim w ≤ dim w' :=
  Nat.sub_le_sub_right (Finset.card_le_card h) 1

theorem active_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm G)
    (he : ∀ i g, w' (σ i) (τ g) = w i g) :
    active w' = (active w).map σ.toEmbedding := by
  ext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_active, mem_active,
    ← Equiv.sum_comp τ (w' (σ i))]
  simp only [he]

theorem dim_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm G)
    (he : ∀ i g, w' (σ i) (τ g) = w i g) : dim w' = dim w := by
  rw [dim, active_perm σ τ he, Finset.card_map, dim]

theorem active_equiv (τ : Equiv.Perm G) (he : ∀ i g, w' i (τ g) = w i g) :
    active w' = active w := by
  ext i
  rw [mem_active, mem_active, ← Equiv.sum_comp τ (w' i)]
  simp only [he]

theorem dim_equiv (τ : Equiv.Perm G) (he : ∀ i g, w' i (τ g) = w i g) :
    dim w' = dim w :=
  dim_perm (Equiv.refl ι) τ he

variable {X : Type*} [TopologicalSpace X] {W : X → ι → G → ℝ}

theorem isOpen_active (hw : Continuous W) (i : ι) : IsOpen {x | i ∈ active (W x)} := by
  simp only [mem_active]
  exact isOpen_lt continuous_const
    (continuous_finsetSum _ fun g _ => (continuous_apply g).comp ((continuous_apply i).comp hw))

theorem isClosed_dim_le (hw : Continuous W) (k : ℕ) : IsClosed {x | dim (W x) ≤ k} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨⋂ i ∈ active (W x), {y | i ∈ active (W y)}, ?_,
    isOpen_biInter_finset (fun i _ => isOpen_active hw i), ?_⟩
  · intro y hy hl
    have hs : active (W x) ⊆ active (W y) :=
      fun i hi => Set.mem_iInter₂.mp hy i hi
    exact hx ((dim_mono hs).trans hl)
  · exact Set.mem_iInter₂.mpr fun _ hi => hi

#print axioms active_nonempty
#print axioms dim_add_one_le
#print axioms dim_perm
#print axioms dim_equiv
#print axioms isClosed_dim_le

end GrossCrossings.Directional.LensJoinDim41
