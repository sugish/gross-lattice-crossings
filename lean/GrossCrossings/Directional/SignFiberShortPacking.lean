import GrossCrossings.Directional.SignFiberShortFlips

/-!
# Packing short flips supported on exceptional coordinates

A success and a set of exceptional coordinates of size at most h/2 are
recoverable from the row obtained by flipping just those coordinates.
Counting sets of a fixed size gives the binomial packing bound.
-/

namespace GrossCrossings.Directional.SignFiberShortPacking

open Finset SignFiberShortFlips
open scoped Classical

variable {ι : Type*}

/-- Flip precisely the coordinates in A. -/
noncomputable def flip (x : ι → Bool) (A : Finset ι) : ι → Bool :=
  fun i => if i ∈ A then !(x i) else x i

private theorem flip_injective (x : ι → Bool) : Function.Injective (flip x) := by
  intro A B h
  ext i
  have hi := congrFun h i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, ha, hb] at hi ⊢

variable [Fintype ι]

/-- Disjointness holds for any family of supports in the exceptional ball. -/
theorem packing_injective {S : Finset (ι → Bool)} {h : ℕ} {T : Finset ι}
    (hT : T ⊆ bad S h) {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, A ⊆ T ∧ A.card ≤ h / 2) :
    Function.Injective (fun p : ↥S × ↥F => flip p.1.val p.2.val) := by
  rintro ⟨x, A⟩ ⟨y, B⟩ he
  change flip x.val A.val = flip y.val B.val at he
  obtain ⟨hA, hA'⟩ := hF A.val A.property
  obtain ⟨hB, hB'⟩ := hF B.val B.property
  have hdif : ∀ i, x.val i ≠ y.val i → i ∈ A.val ∪ B.val := by
    intro i hi
    by_contra ho
    have ha : i ∉ A.val := fun ha => ho (mem_union_left _ ha)
    have hb : i ∉ B.val := fun hb => ho (mem_union_right _ hb)
    exact hi (by simpa [flip, ha, hb] using congrFun he i)
  have hd : hammingDist x.val y.val ≤ h := by
    unfold hammingDist
    have hc : (A.val ∪ B.val).card ≤ h :=
      le_trans (card_union_le _ _) (by omega)
    exact le_trans (card_le_card (fun i hi => hdif i (mem_filter.mp hi).2)) hc
  have hxy : x = y := by
    apply Subtype.ext
    funext i
    by_contra hi
    have ht : i ∈ T := union_subset hA hB (hdif i hi)
    exact (mem_bad.mp (hT ht)) ⟨x.val, x.property, y.val, y.property, hd, hi⟩
  subst y
  have hab : A = B := Subtype.ext (flip_injective _ he)
  subst B
  rfl

/-- All supports in the family can be counted simultaneously. -/
theorem family_bound {S : Finset (ι → Bool)} {h : ℕ} {T : Finset ι}
    (hT : T ⊆ bad S h) {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, A ⊆ T ∧ A.card ≤ h / 2) :
    F.card * S.card ≤ 2 ^ Fintype.card ι := by
  have hp := Fintype.card_le_of_injective _ (packing_injective hT hF)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_bool, mul_comm] at hp
  exact hp

/-- The whole ball, including the empty flip, obeys the same packing bound. -/
theorem ball_bound {S : Finset (ι → Bool)} {h : ℕ} {T : Finset ι}
    (hT : T ⊆ bad S h) :
    (T.powerset.filter fun A => A.card ≤ h / 2).card * S.card ≤ 2 ^ Fintype.card ι := by
  apply family_bound hT
  intro A ha
  obtain ⟨hs, he⟩ := mem_filter.mp ha
  exact ⟨mem_powerset.mp hs, he⟩

/-- Binomial packing at any fixed radius up to half the distance budget. -/
theorem packing_le_of_le {S : Finset (ι → Bool)} {h L : ℕ} {T : Finset ι}
    (hT : T ⊆ bad S h) (hL : L ≤ h / 2) :
    T.card.choose L * S.card ≤ 2 ^ Fintype.card ι := by
  rw [← card_powersetCard]
  apply family_bound hT
  intro A ha
  obtain ⟨hs, he⟩ := mem_powersetCard.mp ha
  exact ⟨hs, he.le.trans hL⟩

/-- In particular take L = ⌊h/2⌋. -/
theorem packing_le {S : Finset (ι → Bool)} {h : ℕ} {T : Finset ι}
    (hT : T ⊆ bad S h) :
    T.card.choose (h / 2) * S.card ≤ 2 ^ Fintype.card ι :=
  packing_le_of_le hT le_rfl

end GrossCrossings.Directional.SignFiberShortPacking
