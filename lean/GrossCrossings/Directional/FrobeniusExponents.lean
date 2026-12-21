import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting exponent vectors in the Frobenius tail bound

In the zero-residue case in §3 of the tail estimate, at least one
coordinate has a stronger bound. Once the total exponent is fixed,
that coordinate and all but one of the others determine the vector.
-/

namespace GrossCrossings.Directional.FrobeniusExponents

variable {ι : Type*} [Fintype ι] {B D s : ℕ}

/-- A prescribed small coordinate costs at most D + 1 choices.
The fixed total eliminates a different coordinate, even in dimension two. -/
theorem card_fixed_small (A : Finset (ι → ℕ)) (i : ι) (hn : 2 ≤ Fintype.card ι)
    (hB : ∀ j ∈ A, ∀ a, j a ≤ B) (hs : ∀ j ∈ A, ∑ a, j a = s)
    (hd : ∀ j ∈ A, j i ≤ D) :
    A.card ≤ (D + 1) * (B + 1) ^ (Fintype.card ι - 2) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨z, hz⟩ := exists_ne i
  let rest := ((Finset.univ : Finset ι).erase i).erase z
  have hzmem : z ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
  have hc : Fintype.card ↥rest = Fintype.card ι - 2 := by
    unfold rest
    rw [Fintype.card_coe, Finset.card_erase_of_mem hzmem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub]
  let encode : ↥A → Fin (D + 1) × (↥rest → Fin (B + 1)) :=
    fun j => (⟨j.val i, Nat.lt_succ_of_le (hd j.val j.property)⟩,
      fun a => ⟨j.val a.val, Nat.lt_succ_of_le (hB j.val j.property a.val)⟩)
  have hinj : Function.Injective encode := by
    intro x y e
    have hi : x.val i = y.val i := congrArg (fun t => t.1.val) e
    have hoff : ∀ a, a ≠ z → x.val a = y.val a := by
      intro a ha
      by_cases hai : a = i
      · subst a
        exact hi
      have hm : a ∈ rest :=
        Finset.mem_erase.mpr ⟨ha, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
      exact congrArg (fun t => (t.2 ⟨a, hm⟩).val) e
    have heq : ∑ a ∈ Finset.univ.erase z, x.val a = ∑ a ∈ Finset.univ.erase z, y.val a :=
      Finset.sum_congr rfl fun a ha => hoff a (Finset.mem_erase.mp ha).1
    have hsum : ∑ a, x.val a = ∑ a, y.val a :=
      (hs x.val x.property).trans (hs y.val y.property).symm
    rw [← Finset.sum_erase_add _ x.val (Finset.mem_univ z),
      ← Finset.sum_erase_add _ y.val (Finset.mem_univ z), heq] at hsum
    have hlast : x.val z = y.val z := Nat.add_left_cancel hsum
    apply Subtype.ext
    funext a
    by_cases h : a = z
    · subst a
      exact hlast
    exact hoff a h
  have h := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, hc] at h
  exact h

/-- Take a union over all possible small coordinates. A vector may have
several such coordinates, so only a union bound is used. -/
theorem card_le_of_exists_small (A : Finset (ι → ℕ)) (hn : 2 ≤ Fintype.card ι)
    (hB : ∀ j ∈ A, ∀ a, j a ≤ B) (hs : ∀ j ∈ A, ∑ a, j a = s)
    (hd : ∀ j ∈ A, ∃ i, j i ≤ D) :
    A.card ≤ Fintype.card ι * (D + 1) * (B + 1) ^ (Fintype.card ι - 2) := by
  classical
  let U := fun i => A.filter (fun j => j i ≤ D)
  have hcover : A ⊆ Finset.univ.biUnion U := by
    intro j hj
    obtain ⟨i, hi⟩ := hd j hj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hj, hi⟩⟩
  have hf (i : ι) (_hi : i ∈ Finset.univ) :
      (U i).card ≤ (D + 1) * (B + 1) ^ (Fintype.card ι - 2) :=
    card_fixed_small (U i) i hn (fun j hj => hB j (Finset.mem_filter.mp hj).1)
      (fun j hj => hs j (Finset.mem_filter.mp hj).1) (fun _ hj => (Finset.mem_filter.mp hj).2)
  have h := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _ hf)
  rw [Finset.card_univ, ← Nat.mul_assoc] at h
  exact h

/-- All exponent vectors in the prescribed box and slice. -/
noncomputable def exponentRows (ι : Type*) [Fintype ι] (B D s : ℕ) : Finset (ι → ℕ) := by
  classical
  exact ((Finset.univ : Finset (ι → Fin (B + 1))).image fun j i => (j i).val).filter
    (fun j => (∑ i, j i) = s ∧ ∃ i, j i ≤ D)

theorem mem_exponentRows {j : ι → ℕ} :
    j ∈ exponentRows ι B D s ↔ (∀ i, j i ≤ B) ∧ (∑ i, j i) = s ∧ ∃ i, j i ≤ D := by
  classical
  unfold exponentRows
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, _, rfl⟩, h⟩
    exact ⟨fun i => Nat.le_of_lt_succ (x i).isLt, h⟩
  · rintro ⟨hB, h⟩
    exact ⟨⟨fun i => ⟨j i, Nat.lt_succ_of_le (hB i)⟩, Finset.mem_univ _, rfl⟩, h⟩

/-- The exponent count used for the zero-residue branch of the tail estimate. -/
theorem exponentRows_card_le (ι : Type*) [Fintype ι] (hn : 2 ≤ Fintype.card ι) (B D s : ℕ) :
    (exponentRows ι B D s).card ≤ Fintype.card ι * (D + 1) * (B + 1) ^ (Fintype.card ι - 2) :=
  card_le_of_exists_small (s := s) _ hn (fun _ h => (mem_exponentRows.mp h).1)
    (fun _ h => (mem_exponentRows.mp h).2.1) (fun _ h => (mem_exponentRows.mp h).2.2)

end GrossCrossings.Directional.FrobeniusExponents
