import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fibers after deleting the support of a shortest long move

Suppose no Hamming distance of successful signs belongs to [L,D).
After deleting any D coordinates, choose an anchor in each nonempty fiber.
Every row in the fiber is within distance strictly below L of the anchor
or is the unique row differing from it on all D deleted coordinates.
-/

namespace GrossCrossings.Directional.SignFiberShortProjection

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Number of subsets of an n-element set of size strictly less than L. -/
def ballSize (n L : ℕ) : ℕ := ∑ j ∈ range L, n.choose j

/-- The support of the difference between two sign vectors. -/
def differences (x y : ι → Bool) : Finset ι := univ.filter fun i => x i ≠ y i

theorem differences_card (x y : ι → Bool) :
    (differences x y).card = hammingDist x y := rfl

theorem differences_injective (x : ι → Bool) : Function.Injective (differences x) := by
  intro y z he
  funext i
  have hi : x i ≠ y i ↔ x i ≠ z i := by
    simpa [differences] using (show i ∈ differences x y ↔ i ∈ differences x z by rw [he])
  generalize x i = a, y i = b, z i = c at hi ⊢
  cases a <;> cases b <;> cases c <;> simp_all

/-- When D is the smallest attained distance at least L, this condition holds.
Only the absence of intermediate distances is used. -/
def Gap (S : Finset (ι → Bool)) (L D : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, L ≤ hammingDist x y → D ≤ hammingDist x y

variable [DecidableEq ι]

/-- Retain exactly the coordinates outside I. -/
def project (I : Finset ι) (x : ι → Bool) : (↥(Iᶜ) → Bool) := fun i => x i.val

/-- Successful rows with a prescribed value on the retained coordinates. -/
def fiber (S : Finset (ι → Bool)) (I : Finset ι) (v : ↥(Iᶜ) → Bool) :=
  S.filter fun x => project I x = v

theorem differences_subset {I : Finset ι} {x y : ι → Bool} (he : project I x = project I y) :
    differences x y ⊆ I := by
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (congrFun he ⟨i, mem_compl.mpr hn⟩)

/-- The exceptional support I is the only possible difference of size at least L. -/
theorem fiber_bound {S : Finset (ι → Bool)} {I : Finset ι} {L : ℕ}
    (hg : Gap S L I.card) (v : ↥(Iᶜ) → Bool) :
    (fiber S I v).card ≤ ballSize I.card L + 1 := by
  rcases (fiber S I v).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  let F := (range L).biUnion fun j => I.powersetCard j
  have hf : F.card ≤ ballSize I.card L := by
    unfold F ballSize
    exact card_biUnion_le.trans (le_of_eq (by simp only [card_powersetCard]))
  have hs : (fiber S I v).image (differences x) ⊆ insert I F := by
    intro A hA
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hA
    obtain ⟨hxS, hxv⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyv⟩ := mem_filter.mp hy
    have hxy := differences_subset (hxv.trans hyv.symm)
    rcases lt_or_ge (hammingDist x y) L with hd | hd
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨hammingDist x y, mem_range.mpr hd,
        mem_powersetCard.mpr ⟨hxy, differences_card x y⟩⟩)
    · exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le hxy (hg x hxS y hyS hd)))
  have hb := (card_le_card hs).trans (card_insert_le I F)
  rw [card_image_of_injective _ (differences_injective x)] at hb
  exact hb.trans (Nat.add_le_add_right hf _)

/-- The coarser bound in ambient dimension for L positive. -/
theorem fiber_bound_ambient {S : Finset (ι → Bool)} {I : Finset ι} {L : ℕ}
    (hg : Gap S L I.card) (hL : 0 < L) (v : ↥(Iᶜ) → Bool) :
    (fiber S I v).card ≤ 2 * ∑ j ∈ range L, (Fintype.card ι).choose j := by
  have hm : ballSize I.card L ≤ ballSize (Fintype.card ι) L :=
    sum_le_sum fun j _ => Nat.choose_le_choose j I.card_le_univ
  have ho : 1 ≤ ballSize (Fintype.card ι) L := by
    unfold ballSize
    simpa only [Nat.choose_zero_right] using
      (single_le_sum (f := fun j => (Fintype.card ι).choose j)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hL))
  rw [two_mul]
  exact (fiber_bound hg v).trans (Nat.add_le_add hm ho)

/-- The image must retain at least the number of successes divided by the
size bound on each fiber. -/
theorem projection_bound {S : Finset (ι → Bool)} {I : Finset ι} {L : ℕ}
    (hg : Gap S L I.card) :
    S.card ≤ (S.image (project I)).card * (ballSize I.card L + 1) := by
  calc
    S.card = ∑ v ∈ S.image (project I), (fiber S I v).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ _v ∈ S.image (project I), (ballSize I.card L + 1) :=
      sum_le_sum fun v _ => fiber_bound hg v
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Cross-multiplied density comparison for the projection.
The domain cube has m coordinates and the image cube has m − D. -/
theorem projection_ratio {S : Finset (ι → Bool)} {I : Finset ι} {L : ℕ}
    (hg : Gap S L I.card) :
    (2 ^ I.card * S.card) * 2 ^ Iᶜ.card ≤
      ((S.image (project I)).card * (ballSize I.card L + 1)) * 2 ^ Fintype.card ι := by
  rw [mul_comm (2 ^ I.card), mul_assoc, ← pow_add, card_add_card_compl]
  exact Nat.mul_le_mul_right _ (projection_bound hg)

/-- Absolute density bound from the absence of intermediate distances. -/
theorem density_bound {S : Finset (ι → Bool)} {I : Finset ι} {L : ℕ}
    (hg : Gap S L I.card) :
    2 ^ I.card * S.card ≤ 2 ^ Fintype.card ι * (ballSize I.card L + 1) := by
  have hp := (S.image (project I)).card_le_univ
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hp
  refine le_trans (Nat.mul_le_mul_left _ ((projection_bound hg).trans
    (Nat.mul_le_mul_right _ hp))) ?_
  rw [← mul_assoc, ← pow_add, card_add_card_compl]

omit [DecidableEq ι] in
/-- A shortest pair at distance at least L supplies the required support. -/
theorem exists_gap {S : Finset (ι → Bool)} {L : ℕ}
    (h : ∃ x ∈ S, ∃ y ∈ S, L ≤ hammingDist x y) :
    ∃ x ∈ S, ∃ y ∈ S, L ≤ hammingDist x y ∧ Gap S L (differences x y).card := by
  classical
  let P := (S ×ˢ S).filter fun p => L ≤ hammingDist p.1 p.2
  have hn : P.Nonempty := by
    obtain ⟨x, hx, y, hy, hl⟩ := h
    exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hl⟩⟩
  obtain ⟨⟨x, y⟩, hp, hmin⟩ := P.exists_min_image (fun p => hammingDist p.1 p.2) hn
  obtain ⟨hm, hl⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  refine ⟨x, hx, y, hy, hl, ?_⟩
  intro a ha b hb hL
  exact hmin (a, b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hL⟩)

end GrossCrossings.Directional.SignFiberShortProjection
