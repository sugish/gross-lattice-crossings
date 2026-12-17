import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Separating rows with a large common divisor

For a finite family, the degree bound and symmetry are inputs.  Neither
the arithmetic estimate of the degree nor bounds for the sums on one
colour are assumed by the finite Cauchy inequality.
-/

open Finset
namespace GrossCrossings.Directional.CrossColour

variable {ι : Type*} {k : ℕ}

theorem greedy (adj : ι → ι → Prop) [DecidableRel adj]
    (sym : ∀ i j, adj i j → adj j i) (hk : 0 < k)
    (s : Finset ι) (deg : ∀ i ∈ s, (s.filter (adj i)).card < k) :
    ∃ c : ι → Fin k, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adj i j → c i ≠ c j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := Finset.subset_insert _ _
    have sm (j : ι) : (s.filter (adj j)).card ≤ ((insert i s).filter (adj j)).card :=
      card_le_card (filter_subset_filter _ sub)
    obtain ⟨c, hc⟩ := ih (fun j hj => lt_of_le_of_lt (sm j) (deg j (sub hj)))
    have fewer : ((s.filter (adj i)).image c).card < (univ : Finset (Fin k)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (sm i)) (deg i (mem_insert_self i s))
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card fewer
    have unused : ∀ j ∈ s, adj i j → c j ≠ a :=
      fun j hj hij eq => ha (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hij⟩, eq⟩)
    refine ⟨fun j => if j = i then a else c j, ?_⟩
    intro j hj l hl ne e
    change (if j = i then a else c j) ≠ (if l = i then a else c l)
    rcases mem_insert.mp hj with eq | hjs
    · subst j
      have hls := (mem_insert.mp hl).resolve_left (Ne.symm ne)
      rw [if_pos rfl, if_neg (Ne.symm ne)]
      exact (unused l hls e).symm
    · have hji : j ≠ i := ne_of_mem_of_not_mem hjs hi
      rcases mem_insert.mp hl with eq | hls
      · subst l
        rw [if_neg hji, if_pos rfl]
        exact unused j hjs (sym _ _ e)
      · have hli : l ≠ i := ne_of_mem_of_not_mem hls hi
        rw [if_neg hji, if_neg hli]
        exact hc j hjs l hls ne e

variable {E : Type*} [SeminormedAddCommGroup E]

theorem split_square (s : Finset ι) (c : ι → Fin k) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤
      (k : ℝ) * ∑ a : Fin k, ‖∑ i ∈ s with c i = a, f i‖ ^ 2 := by
  let b (a : Fin k) := ∑ i ∈ s with c i = a, f i
  have total : ∑ a, b a = ∑ i ∈ s, f i := sum_fiberwise s c f
  calc
    _ = ‖∑ a, b a‖ ^ 2 := by rw [total]
    _ ≤ (∑ a, ‖b a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (k : ℝ) * ∑ a, ‖b a‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k))
        (fun _ => (1 : ℝ)) (fun a => ‖b a‖)

theorem split_energy {κ : Type*} (s : Finset ι) (t : Finset κ)
    (c : ι → Fin k) (z : ι → κ → E) :
    (∑ u ∈ t, ‖∑ i ∈ s, z i u‖ ^ 2) ≤
      (k : ℝ) * ∑ a : Fin k, ∑ u ∈ t, ‖∑ i ∈ s with c i = a, z i u‖ ^ 2 := by
  rw [Finset.sum_comm (s := univ) (t := t), Finset.mul_sum]
  exact sum_le_sum (fun u _ => split_square s c (fun i => z i u))

theorem short_margin {a g δ : ℝ} (h : a + δ ≤ 3746875 / 10000000 + g) :
    a - 2 * (624625 / 1000000) + (1 / 8 - g) +
      (624625 / 1000000) + 1249375 / 10000000 ≤ -δ := by
  linarith

end GrossCrossings.Directional.CrossColour
