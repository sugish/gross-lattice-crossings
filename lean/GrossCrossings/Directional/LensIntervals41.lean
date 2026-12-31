import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Intersections of consecutive vertex intervals with a slice

Weights may vanish. The total length formula holds for closed, degenerate
slices too. We telescope the differences of the clamped endpoint values
by adjoining the greatest vertex of an initial segment.
-/

noncomputable section

namespace GrossCrossings.Directional.LensIntervals41

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def before (w : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ Finset.univ.filter (· < i), w j

def after (w : ι → ℝ) (i : ι) : ℝ := before w i + w i

def overlap (w : ι → ℝ) (a b : ℝ) (i : ι) : ℝ :=
  max 0 (min (after w i) b - max (before w i) a)

variable {w : ι → ℝ} {i j : ι} {a b : ℝ}

theorem overlap_nonneg (w : ι → ℝ) (a b : ℝ) (i : ι) :
    0 ≤ overlap w a b i := le_max_left _ _

theorem overlap_le (hw : 0 ≤ w i) (a b : ℝ) : overlap w a b i ≤ w i := by
  apply max_le hw
  have h := sub_le_sub (min_le_left (after w i) b) (le_max_left (before w i) a)
  simpa only [after, add_sub_cancel_left] using h

theorem overlap_pos (h : 0 < overlap w a b i) :
    before w i < b ∧ a < after w i := by
  have hlt := sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_right _ _)),
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_left _ _))⟩

theorem before_nonneg (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ before w i :=
  Finset.sum_nonneg (fun j _ => hw j)

theorem after_le_before (hw : ∀ i, 0 ≤ w i) (hij : i < j) :
    after w i ≤ before w j := by
  have hi : i ∉ Finset.univ.filter (· < i) := by simp
  unfold after before
  rw [add_comm, ← Finset.sum_insert hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hw k)
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.trans hij⟩

section Continuity

variable {X : Type*} [TopologicalSpace X] {v : X → ι → ℝ} {l u : X → ℝ}

theorem continuous_before (hv : Continuous v) (i : ι) :
    Continuous (fun x => before (v x) i) := by
  unfold before
  exact continuous_finsetSum _ (fun j _ => (continuous_apply j).comp hv)

theorem continuous_after (hv : Continuous v) (i : ι) :
    Continuous (fun x => after (v x) i) :=
  (continuous_before hv i).add ((continuous_apply i).comp hv)

theorem continuous_overlap (hv : Continuous v) (hl : Continuous l) (hu : Continuous u)
    (i : ι) : Continuous (fun x => overlap (v x) (l x) (u x) i) :=
  continuous_const.max (((continuous_after hv i).min hu).sub ((continuous_before hv i).max hl))

end Continuity

/-- Telescoping holds for any endpoint function, with no monotonicity
requirement on the weights. -/
theorem telescope (w : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i, (f (after w i) - f (before w i))) = f (∑ i, w i) - f 0 := by
  suffices h : ∀ s : Finset ι, (∀ i ∈ s, ∀ j, j < i → j ∈ s) →
      (∑ i ∈ s, (f (after w i) - f (before w i))) = f (∑ i ∈ s, w i) - f 0 from
    h Finset.univ (fun _ _ j _ => Finset.mem_univ j)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    intro h
    have hni : i ∉ s := fun e => lt_irrefl _ (hi i e)
    have hs : ∀ k ∈ s, ∀ j, j < k → j ∈ s := by
      intro k hk j hj
      exact (Finset.mem_insert.mp (h k (Finset.mem_insert_of_mem hk) j hj)).resolve_left
        (hj.trans (hi k hk)).ne
    have he : Finset.univ.filter (· < i) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj => (Finset.mem_insert.mp (h i (Finset.mem_insert_self _ _) j hj)).resolve_left
        hj.ne, hi j⟩
    have hb : before w i = ∑ j ∈ s, w j := by rw [before, he]
    rw [Finset.sum_insert hni, Finset.sum_insert hni, ih hs, after, hb, add_comm (w i)]
    exact sub_add_sub_cancel _ _ _

/-- Length of an intersection as a difference of clamped endpoint values. -/
theorem overlap_eq (hw : 0 ≤ w i) (hab : a ≤ b) :
    overlap w a b i = min (max (after w i) a) b - min (max (before w i) a) b := by
  have hxy : before w i ≤ after w i := le_add_of_nonneg_right hw
  unfold overlap
  rcases le_total (after w i) a with h | h
  · rw [max_eq_right h, max_eq_right (hxy.trans h), min_eq_left hab, sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans h))
  rw [max_eq_left h]
  rcases le_total b (before w i) with hb | hb
  · rw [min_eq_right (hb.trans hxy), min_eq_right (hb.trans (le_max_left _ _)), sub_self]
    exact max_eq_left (sub_nonpos.mpr (hb.trans (le_max_left _ _)))
  have hmax : max (before w i) a ≤ b := max_le hb hab
  rw [min_eq_left hmax]
  exact max_eq_right (sub_nonneg.mpr (le_min (max_le hxy h) hmax))

theorem sum_overlap (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ i, overlap w a b i = b - a := by
  calc
    _ = ∑ i, (min (max (after w i) a) b - min (max (before w i) a) b) :=
      Finset.sum_congr rfl (fun i _ => overlap_eq (hw i) hab)
    _ = min (max (∑ i, w i) a) b - min (max 0 a) b :=
      telescope w (fun x => min (max x a) b)
    _ = _ := by
      rw [hs, max_eq_left (hab.trans hb), min_eq_right hb, max_eq_right ha, min_eq_left hab]

#print axioms continuous_overlap
#print axioms after_le_before
#print axioms sum_overlap

end GrossCrossings.Directional.LensIntervals41
