import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Card

/-! # Cell dimensions in a product of lens spaces

The slots are indexed by `Fin t`. Each of the two sphere quotients has
dimension `2*q - 1`. A list of selected slots can contain repetitions,
and the selections in the two factors can overlap.
-/

namespace GrossCrossings.Directional.LensWeight37

open Finset

variable {t n w q Q s j : ℕ}

/-- A lower bound on selected slots costs the bound times their cardinality. -/
theorem selected_le (d : Fin t → ℕ) (J : Finset (Fin t))
    (hJ : ∀ i ∈ J, n ≤ d i) : J.card * n ≤ ∑ i, d i := by
  calc
    _ = ∑ _i ∈ J, n := by simp
    _ ≤ ∑ i ∈ J, d i := sum_le_sum hJ
    _ ≤ ∑ i, d i := sum_le_sum_of_subset (subset_univ J)

theorem factor_lt (d : Fin t → ℕ) (hd : (∑ i, d i) < 2 * q)
    (hQ : Q * n = 2 * q) (J : Finset (Fin t)) (hJ : ∀ i ∈ J, n ≤ d i) :
    J.card < Q := by
  apply Nat.lt_of_not_le
  intro h
  have := (Nat.mul_le_mul_right n h).trans (selected_le d J hJ)
  omega

/-- One factor cannot supply the full weight on `Q` distinct slots. -/
theorem factor_impossible (d : Fin t → ℕ) (hq : 0 < q)
    (hd : (∑ i, d i) ≤ 2 * q - 1) (hQ : Q * n = 2 * q)
    (J : Finset (Fin t)) (hcard : Q ≤ J.card) (hJ : ∀ i ∈ J, n ≤ d i) : False :=
  (factor_lt d (by omega) hQ J hJ).not_ge hcard

theorem factor_list (d : Fin t → ℕ) (hq : 0 < q)
    (hd : (∑ i, d i) ≤ 2 * q - 1) (hQ : Q * n = 2 * q)
    (l : List (Fin t)) (hcard : Q ≤ l.toFinset.card) (hl : ∀ i ∈ l, n ≤ d i) : False :=
  factor_impossible d hq hd hQ l.toFinset hcard fun i hi => hl i (List.mem_toFinset.mp hi)

theorem factor_image {ι : Type*} (d : Fin t → ℕ) (hq : 0 < q)
    (hd : (∑ i, d i) ≤ 2 * q - 1) (hQ : Q * n = 2 * q)
    (J : Finset ι) (f : ι → Fin t) (hcard : Q ≤ (J.image f).card)
    (hJ : ∀ i ∈ J, n ≤ d (f i)) : False := by
  apply factor_impossible d hq hd hQ (J.image f) hcard
  intro i hi
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
  exact hJ r hr

/-- Even if the two sets of large slots overlap, they cannot together
cover `2*Q - 1` or more slots. -/
theorem both_small (d₁ d₂ : Fin t → ℕ) (hq : 0 < q)
    (h₁ : (∑ i, d₁ i) ≤ 2 * q - 1) (h₂ : (∑ i, d₂ i) ≤ 2 * q - 1)
    (hQ : Q * n = 2 * q) (ht : 2 * Q - 1 ≤ t) :
    ∃ i, d₁ i < n ∧ d₂ i < n := by
  let J₁ := univ.filter fun i => n ≤ d₁ i
  let J₂ := univ.filter fun i => n ≤ d₂ i
  have hA := factor_lt d₁ (by omega) hQ J₁ (fun _ h => (mem_filter.mp h).2)
  have hB := factor_lt d₂ (by omega) hQ J₂ (fun _ h => (mem_filter.mp h).2)
  by_contra h
  have hc : (univ : Finset (Fin t)) ⊆ J₁ ∪ J₂ := by
    intro i hi
    by_cases h₁i : n ≤ d₁ i
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, h₁i⟩))
    · have h₂i : n ≤ d₂ i := Nat.le_of_not_lt fun h' => h ⟨i, Nat.lt_of_not_ge h₁i, h'⟩
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, h₂i⟩))
  have := (card_le_card hc).trans (card_union_le J₁ J₂)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- After subtracting the common lower bound, at most `w` units remain. -/
theorem excess_le (d : Fin t → ℕ) (h : (∑ i, d i) ≤ t * n + w)
    (hbase : ∀ i, n ≤ d i) : (∑ i, (d i - n)) ≤ w := by
  have he : (∑ i, (n + (d i - n))) = ∑ i, d i :=
    sum_congr rfl fun i _ => Nat.add_sub_of_le (hbase i)
  have hconst : (∑ _i : Fin t, n) = t * n := by simp
  rw [sum_add_distrib, hconst] at he
  omega

/-- The distinguished slot is counted only once, even when listed among
the marked slots. -/
theorem marked_le (d : Fin t → ℕ) (h : (∑ i, d i) ≤ t * n + w)
    (hbase : ∀ i, n ≤ d i) (a : Fin t) (J : Finset (Fin t))
    (hJ : ∀ i ∈ J, i ≠ a → n + 1 ≤ d i) :
    d a - n + (J.erase a).card ≤ w := by
  have hcount : (J.erase a).card ≤ ∑ i ∈ J.erase a, (d i - n) := by
    calc
      _ = ∑ _i ∈ J.erase a, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hia, hiJ⟩ := mem_erase.mp hi
        have := hJ i hiJ hia
        omega
  have hs : (∑ i ∈ insert a (J.erase a), (d i - n)) ≤ ∑ i, (d i - n) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (notMem_erase a J)] at hs
  exact (Nat.add_le_add_left hcount _).trans (hs.trans (excess_le d h hbase))

theorem marked_impossible (d₁ d₂ : Fin t → ℕ)
    (h : (∑ i, (d₁ i + d₂ i)) ≤ t * n + w) (a : Fin t)
    (ha : n + s ≤ d₁ a) (ho : ∀ i, i ≠ a → n ≤ d₁ i + d₂ i)
    (J : Finset (Fin t)) (hJ : ∀ i ∈ J, i ≠ a → n + 1 ≤ d₁ i + d₂ i)
    (hj : j ≤ (J.erase a).card) (hw : w < s + j) : False := by
  have hb : ∀ i, n ≤ d₁ i + d₂ i := by
    intro i
    by_cases hi : i = a
    · subst i
      omega
    · exact ho i hi
  have := marked_le (fun i => d₁ i + d₂ i) h hb a J hJ
  omega

theorem marked_list (d₁ d₂ : Fin t → ℕ)
    (h : (∑ i, (d₁ i + d₂ i)) ≤ t * n + w) (a : Fin t)
    (ha : n + s ≤ d₁ a) (ho : ∀ i, i ≠ a → n ≤ d₁ i + d₂ i)
    (l : List (Fin t)) (hl : ∀ i ∈ l, i ≠ a → n + 1 ≤ d₁ i + d₂ i)
    (hj : j ≤ (l.toFinset.erase a).card) (hw : w < s + j) : False :=
  marked_impossible d₁ d₂ h a ha ho l.toFinset
    (fun i hi => hl i (List.mem_toFinset.mp hi)) hj hw

theorem slot_le (d : Fin t → ℕ) (h : (∑ i, d i) ≤ t * n + w)
    (hbase : ∀ i, n ≤ d i) (a : Fin t) : d a ≤ n + w := by
  have := marked_le d h hbase a ∅ (by simp)
  omega

/-- One varying slot can start a dimension lower. Adding the interval to
that slot increases the total allowance by one. -/
theorem homotopy_bounds (d : Fin t → ℕ) (h : (∑ i, d i) ≤ t * n + w)
    (a : Fin t) (ha : n - 1 ≤ d a) (ho : ∀ i, i ≠ a → n ≤ d i) :
    d a ≤ (n + w + 1) - 1 ∧ ∀ i, d i ≤ n + w + 1 := by
  let d' (i : Fin t) := d i + if i = a then 1 else 0
  have h' : (∑ i, d' i) ≤ t * n + (w + 1) := by
    have hone : (∑ i : Fin t, if i = a then (1 : ℕ) else 0) = 1 := by
      rw [sum_eq_single_of_mem a (mem_univ a) (fun _ _ hi => if_neg hi), if_pos rfl]
    simp only [d', sum_add_distrib, hone]
    omega
  have hb : ∀ i, n ≤ d' i := by
    intro i
    by_cases hi : i = a
    · subst i
      simp only [d', if_true]
      omega
    · simpa [d', hi] using ho i hi
  have hbound := slot_le d' h' hb
  constructor
  · have hs := hbound a
    simp only [d', if_true] at hs
    omega
  · intro i
    exact (Nat.le_add_right _ _).trans ((hbound i).trans_eq (Nat.add_assoc n w 1).symm)

#print axioms factor_impossible
#print axioms both_small
#print axioms marked_impossible
#print axioms homotopy_bounds

end GrossCrossings.Directional.LensWeight37
