import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Powerset

/-!
# Coordinates changed by short moves among successful sign rows

Fix a set S of successful sign rows. If its density exceeds 2⁻ˢ, fewer than
s coordinates stay fixed across every pair of successes within Hamming
distance s. The argument only projects onto the complementary coordinates.
-/

namespace GrossCrossings.Directional.SignFiberShortFlips

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Some two successful rows at distance at most s differ at this coordinate. -/
def Good (S : Finset (ι → Bool)) (s : ℕ) (i : ι) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, hammingDist x y ≤ s ∧ x i ≠ y i

/-- The exceptional coordinates for the given successful set and distance budget. -/
noncomputable def bad (S : Finset (ι → Bool)) (s : ℕ) : Finset ι :=
  univ.filter fun i => ¬ Good S s i

theorem mem_bad {S : Finset (ι → Bool)} {s : ℕ} {i : ι} :
    i ∈ bad S s ↔ ¬ Good S s i := by
  simp [bad]

/-- Forgetting at most s exceptional coordinates is injective on successes. -/
theorem projection_injective {S : Finset (ι → Bool)} {s : ℕ} {I : Finset ι}
    (hI : I ⊆ bad S s) (hs : I.card ≤ s) :
    Function.Injective (fun x : S => fun i : ↥(Iᶜ) => x.val i.val) := by
  intro x y hxy
  have hout : ∀ i ∉ I, x.val i = y.val i := by
    intro i hi
    exact congrFun hxy ⟨i, mem_compl.mpr hi⟩
  have hd : hammingDist x.val y.val ≤ s := by
    unfold hammingDist
    apply le_trans (card_le_card ?_) hs
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (hout i hn)
  apply Subtype.ext
  funext i
  by_contra hne
  have hi : i ∈ I := by_contra fun hn => hne (hout i hn)
  exact (mem_bad.mp (hI hi)) ⟨x.val, x.property, y.val, y.property, hd, hne⟩

/-- Quantitative upper bound on the density forced by an exceptional set. -/
theorem count_bound {S : Finset (ι → Bool)} {s : ℕ} {I : Finset ι}
    (hI : I ⊆ bad S s) (hs : I.card ≤ s) :
    2 ^ I.card * S.card ≤ 2 ^ Fintype.card ι := by
  have h := Fintype.card_le_of_injective _ (projection_injective hI hs)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
  calc
    2 ^ I.card * S.card ≤ 2 ^ I.card * 2 ^ Iᶜ.card := Nat.mul_le_mul_left _ h
    _ = 2 ^ Fintype.card ι := by rw [← pow_add, card_add_card_compl]

/-- Any density strictly above 2⁻ˢ leaves fewer than s exceptional coordinates. -/
theorem card_bad_lt {S : Finset (ι → Bool)} {s : ℕ}
    (h : 2 ^ Fintype.card ι < 2 ^ s * S.card) :
    (bad S s).card < s := by
  by_contra! hbad
  obtain ⟨I, hI, hi⟩ := exists_subset_card_eq hbad
  exact h.not_ge (hi ▸ count_bound hI hi.le)

end GrossCrossings.Directional.SignFiberShortFlips
