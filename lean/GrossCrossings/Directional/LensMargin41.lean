import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-! Continuous margins detecting the strict maximum of a finite real family. -/

noncomputable section

namespace GrossCrossings.Directional.LensMargin41

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

private theorem others (i : ι) : (univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩

/-- The positive part of the gap between one value and the best alternative. -/
def margin (f : ι → ℝ) (i : ι) : ℝ :=
  max 0 (f i - (univ.erase i).sup' (others i) f)

theorem margin_nonneg (f : ι → ℝ) (i : ι) : 0 ≤ margin f i := le_max_left _ _

theorem pos_iff (f : ι → ℝ) (i : ι) :
    0 < margin f i ↔ ∀ j, j ≠ i → f j < f i := by
  rw [margin, lt_max_iff, lt_self_iff_false, false_or, sub_pos, sup'_lt_iff]
  simp only [mem_erase, mem_univ, and_true]

theorem eq_zero_of_ne {f : ι → ℝ} {i j : ι} (hi : 0 < margin f i) (hj : j ≠ i) :
    margin f j = 0 := by
  apply le_antisymm _ (margin_nonneg f j)
  exact le_of_not_gt fun h => ((pos_iff f i).mp hi j hj).not_gt ((pos_iff f j).mp h i hj.symm)

theorem unique {f : ι → ℝ} {i j : ι} (hi : 0 < margin f i) (hj : 0 < margin f j) :
    i = j := by
  by_contra h
  exact hj.ne' (eq_zero_of_ne hi (Ne.symm h))

theorem exists_pos {f : ι → ℝ} (hf : Function.Injective f) : ∃ i, 0 < margin f i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
  exact ⟨i, (pos_iff f i).mpr fun j hj => (hi j (mem_univ j)).lt_of_ne (hf.ne hj)⟩

theorem continuous_margin {X : Type*} [TopologicalSpace X] {F : X → ι → ℝ}
    (hf : ∀ i, Continuous (fun x => F x i)) (i : ι) :
    Continuous (fun x => margin (F x) i) :=
  continuous_const.max ((hf i).sub
    (Continuous.finset_sup'_apply (f := fun j x => F x j) (others i) (fun j _ => hf j)))

theorem continuous_margin_map (I : Type*) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Continuous (margin (ι := I)) :=
  continuous_pi (fun i => continuous_margin (F := fun f : I → ℝ => f) continuous_apply i)

@[simp] theorem margin_const (a : ℝ) (i : ι) : margin (fun _ => a) i = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  apply le_antisymm _ (margin_nonneg _ _)
  exact le_of_not_gt fun h => (lt_irrefl a) ((pos_iff _ _).mp h j hj)

@[simp] theorem margin_zero (i : ι) : margin (0 : ι → ℝ) i = 0 := margin_const 0 i

theorem margin_perm (f : ι → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    margin (f ∘ σ) i = margin f (σ i) := by
  have he : (univ.erase i).sup' (others i) (f ∘ σ) =
      (univ.erase (σ i)).sup' (others (σ i)) f := by
    apply le_antisymm
    · apply sup'_le
      intro j hj
      exact le_sup' f (mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp hj).1, mem_univ _⟩)
    · apply sup'_le
      intro j hj
      obtain ⟨k, rfl⟩ := σ.surjective j
      have hki : k ≠ i := fun h => (mem_erase.mp hj).1 (congrArg σ h)
      exact le_sup' (f ∘ σ) (mem_erase.mpr ⟨hki, mem_univ _⟩)
  rw [margin, margin, he, Function.comp_apply]

theorem equiv (f : ι → ℝ) (σ : Equiv.Perm ι) : margin (f ∘ σ) = margin f ∘ σ :=
  funext (margin_perm f σ)

theorem margin_reindex {f g : ι → ℝ} (σ : Equiv.Perm ι) (h : ∀ j, f (σ j) = g j)
    (i : ι) : margin f (σ i) = margin g i := by
  have he : f ∘ σ = g := funext h
  rw [← margin_perm, he]

#print axioms pos_iff
#print axioms eq_zero_of_ne
#print axioms unique
#print axioms exists_pos
#print axioms continuous_margin
#print axioms margin_zero
#print axioms equiv
#print axioms margin_reindex

end GrossCrossings.Directional.LensMargin41
