import GrossCrossings.Directional.SignFiberShortProjection

/-!
# Three binary words in a coordinate subcube

Each varying coordinate contributes at most two to the sum of the three
pairwise distances. A separated family can therefore contain at most two
successes per small subcube. Projecting away its varying coordinates
bounds the density of successes.
-/

namespace GrossCrossings.Directional.SignFiberThreeWords

open Finset SignFiberShortProjection
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- A lower bound for the Hamming distances of all distinct successes. -/
def Separated (S : Finset (ι → Bool)) (D : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ hammingDist x y

private theorem count_on {x y : ι → Bool} {I : Finset ι}
    (h : differences x y ⊆ I) :
    hammingDist x y = ∑ i ∈ I, if x i ≠ y i then (1 : ℕ) else 0 := by
  rw [sum_boole, Nat.cast_id, hammingDist]
  congr 1
  ext i
  constructor
  · intro hi
    exact mem_filter.mpr ⟨h hi, (mem_filter.mp hi).2⟩
  · intro hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

/-- Only coordinates where the three words can differ need to be charged. -/
theorem three_on {x y z : ι → Bool} {I : Finset ι}
    (hxy : differences x y ⊆ I) (hyz : differences y z ⊆ I)
    (hzx : differences z x ⊆ I) :
    hammingDist x y + hammingDist y z + hammingDist z x ≤ 2 * I.card := by
  rw [count_on hxy, count_on hyz, count_on hzx, ← sum_add_distrib, ← sum_add_distrib]
  refine le_trans (sum_le_sum (g := fun _ => (2 : ℕ)) ?_) ?_
  · intro i _
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> decide
  · rw [sum_const, smul_eq_mul, mul_comm]

/-- The binary three-word bound in the entire cube. -/
theorem three_distances (x y z : ι → Bool) :
    hammingDist x y + hammingDist y z + hammingDist z x ≤ 2 * Fintype.card ι := by
  simpa only [card_univ] using three_on (subset_univ (differences x y))
    (subset_univ (differences y z)) (subset_univ (differences z x))

/-- A separated family supported on a small set of varying coordinates
has at most two elements. -/
theorem at_most_two {S : Finset (ι → Bool)} {I : Finset ι} {D : ℕ}
    (hs : Separated S D) (hi : 2 * I.card < 3 * D)
    (hv : ∀ x ∈ S, ∀ y ∈ S, differences x y ⊆ I) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  by_cases hex : ∃ y ∈ S, y ≠ x
  · obtain ⟨y, hy, hyx⟩ := hex
    refine le_trans (card_le_card ?_) (card_le_two (a := x) (b := y))
    intro z hz
    by_contra h
    have hzx : z ≠ x := fun he => h (mem_insert.mpr (Or.inl he))
    have hzy : z ≠ y := fun he => h (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
    have hb := three_on (hv x hx y hy) (hv y hy z hz) (hv z hz x hx)
    have h₁ := hs x hx y hy hyx.symm
    have h₂ := hs y hy z hz hzy.symm
    have h₃ := hs z hz x hx hzx
    omega
  · refine le_trans (card_le_card ?_) (card_le_two (a := x) (b := x))
    intro z hz
    have he : z = x := by_contra fun hn => hex ⟨z, hz, hn⟩
    exact mem_insert.mpr (Or.inl he)

/-- Fixing the complement of a sufficiently small block leaves at most two successes. -/
theorem fiber_le_two [DecidableEq ι] {S : Finset (ι → Bool)} {I : Finset ι} {D : ℕ}
    (hs : Separated S D) (hi : 2 * I.card < 3 * D) (v : ↥(Iᶜ) → Bool) :
    (fiber S I v).card ≤ 2 := by
  refine at_most_two ?_ hi ?_
  · intro x hx y hy hxy
    exact hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
  · intro x hx y hy
    exact differences_subset ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- Density bound when a coordinate block of the indicated size exists. -/
theorem density_on [DecidableEq ι] {S : Finset (ι → Bool)} {I : Finset ι} {D : ℕ}
    (hs : Separated S D) (hi : 2 * I.card < 3 * D) :
    S.card ≤ 2 ^ Iᶜ.card * 2 := by
  calc
    S.card = ∑ v ∈ S.image (project I), (fiber S I v).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ _v ∈ S.image (project I), 2 := sum_le_sum fun v _ => fiber_le_two hs hi v
    _ ≤ 2 ^ Iᶜ.card * 2 := by
      rw [sum_const, smul_eq_mul]
      have hp := (S.image (project I)).card_le_univ
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hp
      exact Nat.mul_le_mul_right _ hp

/-- If the density is above 2⁻ˢ and 3D exceeds 2(s+1), the dimension
is at most s and there are at most two successful words. -/
theorem dimension_and_card {S : Finset (ι → Bool)} {s D : ℕ}
    (hs : Separated S D) (hd : 2 ^ Fintype.card ι < 2 ^ s * S.card)
    (hD : 2 * (s + 1) < 3 * D) :
    Fintype.card ι ≤ s ∧ S.card ≤ 2 := by
  classical
  have hn : Fintype.card ι ≤ s := by
    by_contra! hn
    have hu : s + 1 ≤ (univ : Finset ι).card := by rw [card_univ]; exact hn
    obtain ⟨I, _, hi⟩ := exists_subset_card_eq hu
    have hb := density_on (I := I) hs (by rw [hi]; exact hD)
    apply hd.not_ge
    calc
      2 ^ s * S.card ≤ 2 ^ s * (2 ^ Iᶜ.card * 2) := Nat.mul_le_mul_left _ hb
      _ = 2 ^ Fintype.card ι := by
        rw [mul_comm (2 ^ Iᶜ.card), ← mul_assoc, ← pow_succ, ← hi,
          ← pow_add, card_add_card_compl]
  refine ⟨hn, at_most_two (I := univ) hs ?_ (fun x _ y _ => subset_univ _)⟩
  rw [card_univ]
  omega

end GrossCrossings.Directional.SignFiberThreeWords
