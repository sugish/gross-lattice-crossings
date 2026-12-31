import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Normalized coordinates for a finite join

Each slot carries at most one positive label. All slots share one
denominator, so a slot with zero mass stays empty.
-/

noncomputable section
namespace GrossCrossings.Directional.LensWeightJoin41

variable {ι G : Type*} [Fintype ι] [Fintype G]

/-- Barycentric coordinates with at most one active vertex per slot. -/
structure Valid (w : ι → G → ℝ) : Prop where
  nonneg : ∀ i g, 0 ≤ w i g
  sum_one : ∑ i, ∑ g, w i g = 1
  single : ∀ i g h, 0 < w i g → 0 < w i h → g = h

def total (w : ι → G → ℝ) : ℝ := ∑ i, ∑ g, w i g

def normalize (w : ι → G → ℝ) (i : ι) (g : G) : ℝ := w i g / total w

variable {w : ι → G → ℝ}

theorem total_pos (hn : ∀ i g, 0 ≤ w i g) (hp : ∃ i g, 0 < w i g) :
    0 < total w := by
  obtain ⟨i, g, hi⟩ := hp
  have hle : w i g ≤ ∑ h, w i h :=
    Finset.single_le_sum (f := w i) (fun h _ => hn i h) (Finset.mem_univ g)
  exact (hi.trans_le hle).trans_le (Finset.single_le_sum
    (f := fun j => ∑ h, w j h) (fun j _ => Finset.sum_nonneg fun h _ => hn j h)
    (Finset.mem_univ i))

theorem normalize_zero {i : ι} {g : G} (h : w i g = 0) : normalize w i g = 0 := by
  rw [normalize, h, zero_div]

theorem normalize_eq_zero_iff (hn : ∀ i g, 0 ≤ w i g) (hp : ∃ i g, 0 < w i g)
    (i : ι) (g : G) : normalize w i g = 0 ↔ w i g = 0 := by
  simp [normalize, div_eq_zero_iff, (total_pos hn hp).ne']

theorem normalize_pos_iff (hn : ∀ i g, 0 ≤ w i g) (hp : ∃ i g, 0 < w i g)
    (i : ι) (g : G) : 0 < normalize w i g ↔ 0 < w i g := by
  rw [normalize, lt_div_iff₀ (total_pos hn hp), zero_mul]

theorem valid_normalize (hn : ∀ i g, 0 ≤ w i g)
    (hs : ∀ i g h, 0 < w i g → 0 < w i h → g = h)
    (hp : ∃ i g, 0 < w i g) : Valid (normalize w) where
  nonneg i g := div_nonneg (hn i g) (total_pos hn hp).le
  sum_one := by
    simp only [normalize, ← Finset.sum_div]
    exact div_self (total_pos hn hp).ne'
  single i g h hg hh := hs i g h ((normalize_pos_iff hn hp i g).mp hg)
    ((normalize_pos_iff hn hp i h).mp hh)

theorem Valid.normalize_eq (hw : Valid w) : normalize w = w := by
  funext i g
  rw [normalize, total, hw.sum_one, div_one]

theorem Valid.exists_pos (hw : Valid w) : ∃ i g, 0 < w i g := by
  by_contra! h
  have hz : ∀ i g, w i g = 0 := fun i g => le_antisymm (h i g) (hw.nonneg i g)
  have ho := hw.sum_one
  simp [hz] at ho

section Continuous

variable {X : Type*} [TopologicalSpace X] {u : X → ι → G → ℝ}

theorem continuous_total (hu : Continuous u) : Continuous (fun x => total (u x)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun g _ =>
    (continuous_apply g).comp ((continuous_apply i).comp hu)

theorem continuous_normalize_of_ne (hu : Continuous u) (ht : ∀ x, total (u x) ≠ 0) :
    Continuous (fun x => normalize (u x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro g
  exact ((continuous_apply g).comp ((continuous_apply i).comp hu)).div (continuous_total hu) ht

theorem continuous_normalize (hu : Continuous u) (hn : ∀ x i g, 0 ≤ u x i g)
    (hp : ∀ x, ∃ i g, 0 < u x i g) : Continuous (fun x => normalize (u x)) :=
  continuous_normalize_of_ne hu fun x => (total_pos (hn x) (hp x)).ne'

end Continuous

section Reindex

variable {κ H : Type*} [Fintype κ] [Fintype H] {v : κ → H → ℝ}

/-- Reindexing can use a different permutation of labels in each slot. -/
theorem total_reindex (σ : ι ≃ κ) (τ : ι → G ≃ H)
    (he : ∀ i g, v (σ i) (τ i g) = w i g) : total v = total w := by
  symm
  exact Fintype.sum_equiv σ _ _ fun i =>
    Fintype.sum_equiv (τ i) _ _ fun g => (he i g).symm

theorem normalize_reindex (σ : ι ≃ κ) (τ : ι → G ≃ H)
    (he : ∀ i g, v (σ i) (τ i g) = w i g) (i : ι) (g : G) :
    normalize v (σ i) (τ i g) = normalize w i g := by
  rw [normalize, normalize, total_reindex σ τ he, he]

end Reindex

theorem normalize_perm {w' : ι → G → ℝ} (σ : Equiv.Perm ι) (τ : Equiv.Perm G)
    (he : ∀ i g, w' (σ i) (τ g) = w i g) (i : ι) (g : G) :
    normalize w' (σ i) (τ g) = normalize w i g :=
  normalize_reindex σ (fun _ => τ) he i g

theorem normalize_equiv {w' : ι → G → ℝ} (τ : Equiv.Perm G)
    (he : ∀ i g, w' i (τ g) = w i g) (i : ι) (g : G) :
    normalize w' i (τ g) = normalize w i g :=
  normalize_perm (Equiv.refl ι) τ he i g

#print axioms valid_normalize
#print axioms continuous_normalize
#print axioms normalize_equiv
#print axioms normalize_eq_zero_iff

end GrossCrossings.Directional.LensWeightJoin41
