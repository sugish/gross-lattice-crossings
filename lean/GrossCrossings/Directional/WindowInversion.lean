import GrossCrossings.Directional.WindowMobius
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Rank inversion for the two windows

Use reverse inclusion of generated spaces, so the bottom element is the
span of all short directions. In the Boolean case this is simply the
inclusion order on sets of deleted directions.
-/

namespace GrossCrossings.Directional.WindowInversion

open Finset MeasureTheory IncidenceAlgebra WindowMobius

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [Fintype P] [OrderBot P]

def weight (r : P → ℕ) (j : ℕ) (x : P) : ℤ :=
  ∑ y ∈ univ.filter (fun y => j ≤ r y), mu ℤ x y

def layer (r : P → ℕ) (j i : ℕ) : ℤ :=
  ∑ x ∈ univ.filter (fun x => r x = i), weight r j x

theorem all_ranks (r : P → ℕ) (j n : ℕ) (hr : ∀ x, r x ≤ n) :
    ∑ i ∈ range (n + 1), layer r j i = if j ≤ r ⊥ then 1 else 0 := by
  have h : ∀ x ∈ univ, r x ∈ range (n+1) := fun x _ =>
    mem_range.mpr (Nat.lt_succ_of_le (hr x))
  unfold layer
  rw [sum_fiberwise_of_maps_to h]
  unfold weight
  rw [sum_comm]
  calc
    _ = ∑ y ∈ univ.filter (fun y => j ≤ r y), (if ⊥ = y then 1 else 0 : ℤ) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_Icc_mu_left (𝕜 := ℤ) (⊥ : P) y]
      symm
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      exact apply_eq_zero_of_not_le (by simpa using hx) _
    _ = _ := by simp

theorem top_rank (r : P → ℕ) (j n : ℕ)
    (hr : ∀ x, r x = n → x = ⊥) :
    layer r j n = if r ⊥ = n then weight r j ⊥ else 0 := by
  have h : (univ.filter fun x => r x = n) =
      if r ⊥ = n then {(⊥ : P)} else ∅ := by
    ext x
    by_cases hx : r x = n
    · have he := hr x hx
      subst x
      simp [hx]
    split
    · rename_i h
      have hne : x ≠ ⊥ := by rintro rfl; exact hx h
      simp [hne, hx]
    · simp [hx]
  unfold layer
  rw [h]
  split <;> simp

variable {ι : Type*} [DecidableEq ι]

theorem boolean_mu (s : Finset ι) : mu ℤ (∅ : Finset ι) s = (-1 : ℤ)^s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : (∑ t ∈ s.powerset, mu ℤ (∅ : Finset ι) t) =
        ∑ t ∈ s.powerset, (-1 : ℤ)^t.card := by
      have hm := sum_Icc_mu_right (𝕜 := ℤ) (∅ : Finset ι) s
      rw [Icc_eq_filter_powerset] at hm
      simp only [empty_subset, filter_true] at hm
      have hd := deleted_subsets s 0
      rw [Nat.sub_zero] at hd
      rw [hm, sum_powerset, hd]
      unfold boolean row
      rw [Nat.sub_zero, Int.alternating_sum_range_choose]
      simp [eq_comm]
    have hh : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← add_sum_erase _ _ hh, ← add_sum_erase _ (fun t => (-1 : ℤ)^t.card) hh] at h
    have he : (∑ t ∈ s.powerset.erase s, mu ℤ (∅ : Finset ι) t) =
        ∑ t ∈ s.powerset.erase s, (-1 : ℤ)^t.card := by
      refine sum_congr rfl fun t ht => ih t ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp ht
      exact (mem_powerset.mp hm).ssubset_of_ne hne
    rw [he] at h
    exact add_right_cancel h

theorem boolean_weight [Fintype ι] {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ Fintype.card ι) :
    weight (fun s : Finset ι => Fintype.card ι - s.card) j ∅ =
      boolean (Fintype.card ι) j := by
  let S := univ.filter (fun s : Finset ι => j ≤ Fintype.card ι - s.card)
  have h : ∀ s ∈ S, s.card ∈ range (Fintype.card ι - j + 1) := by
    intro s hs
    have := (mem_filter.mp hs).2
    exact mem_range.mpr (by omega)
  change ∑ s ∈ S, mu ℤ (∅ : Finset ι) s = _
  rw [← sum_fiberwise_of_maps_to h, ← card_univ, ← deleted_subsets]
  refine sum_congr rfl fun k hk => ?_
  have he : (S.filter fun s => s.card = k) = (univ : Finset ι).powersetCard k := by
    rw [card_univ, mem_range] at hk
    ext s
    simp only [S, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    omega
  rw [he]
  exact sum_congr rfl fun _ _ => boolean_mu _

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {E F H : Set Ω} {n j : ℕ} {Q : Ω → Type*}
  [∀ ω, PartialOrder (Q ω)] [∀ ω, LocallyFiniteOrder (Q ω)]
  [∀ ω, DecidableEq (Q ω)] [∀ ω, Fintype (Q ω)] [∀ ω, OrderBot (Q ω)]

/-- In a family of reverse span posets the top coefficient is the only
one requiring geometric input. Take H empty in the first window. -/
theorem rank_probability (r : ∀ ω, Q ω → ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hH : MeasurableSet H)
    (hHF : H ⊆ F)
    (hbound : ∀ ω x, r ω x ≤ n)
    (hunique : ∀ ω x, r ω x = n → x = ⊥)
    (hmem : ∀ ω, (ω ∈ E ↔ j ≤ r ω ⊥) ∧ (ω ∈ F ↔ r ω ⊥ = n))
    (ht : ∀ᵐ ω ∂ν, (ω ∈ F → ω ∉ H → weight (r ω) j ⊥ = boolean n j) ∧
      (ω ∈ H → weight (r ω) j ⊥ = exceptional n j)) :
    ν.real E = (∫ ω, lower n (fun w => layer (r w) j) ω ∂ν) + (-1 : ℝ) ^ (n - j) *
      (((n - 1).choose (j - 1) : ℝ) * ν.real F + ((n - 2).choose (j - 1) : ℝ) * ν.real H) := by
  apply second_window hj hjn hn hE hF hH hHF
  · filter_upwards with ω
    rw [all_ranks (r ω) j n (hbound ω)]
    by_cases h : ω ∈ E
    · rw [if_pos ((hmem ω).1.mp h), Set.indicator_of_mem h]
      simp
    · rw [if_neg (mt (hmem ω).1.mpr h), Set.indicator_of_notMem h]
      simp
  filter_upwards [ht] with ω h
  rw [top_rank (r ω) j n (hunique ω)]
  exact ⟨fun hF' => if_neg (mt (hmem ω).2.mpr hF'),
    fun hF' hH' => (if_pos ((hmem ω).2.mp hF')).trans (h.1 hF' hH'),
    fun hH' => (if_pos ((hmem ω).2.mp (hHF hH'))).trans (h.2 hH')⟩

end Samples

end GrossCrossings.Directional.WindowInversion
