import GrossCrossings.Directional.LensPrimary46Lists

/-! # Exact support of a selected product term

All intermediate lists required by one-slot homotopy obey the same
dimension count. At dimension 2n the unused complementary factors are
nonzero and the stratum is unique.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensJoinAction41 LensMixed44

variable {p N n : ℕ} [Fintype (C p)]
variable (a : ListData p N n true) (b : ListData p N n false)

theorem no_extra {I : Finset (Fin n)} {x : B p N (2*n)} (h : stratum a b I x) :
    (∀ i ∉ I, a.val x.val.1 i ≠ 0) ∧ (∀ i ∈ I, b.val x.val.2 i ≠ 0) := by
  have hx := x.property
  obtain ⟨h₁,h₂⟩ := stratum_bound a b h
  constructor
  · intro i hi he
    have hz := a.bound (insert i I) x.val.1 (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      exact h.1 j hj)
    rw [Finset.card_insert_of_notMem hi] at hz
    rw [Finset.card_compl,Fintype.card_fin] at h₂
    omega
  · intro i hi he
    have hz := b.bound (insert i Iᶜ) x.val.2 (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      exact h.2 j (Finset.mem_compl.mp hj))
    rw [Finset.card_insert_of_notMem (fun hm => Finset.mem_compl.mp hm hi),
      Finset.card_compl,Fintype.card_fin] at hz
    omega

theorem unique {I J : Finset (Fin n)} {x : B p N (2*n)}
    (h : stratum a b I x) (h' : stratum a b J x) : I = J := by
  ext i
  exact ⟨fun hi => Classical.byContradiction fun hj => (no_extra a b h).2 i hi (h'.2 i hj),
    fun hj => Classical.byContradiction fun hi => (no_extra a b h).1 i hi (h'.1 i hj)⟩

theorem complement_ne {A I : Finset (Fin n)} {f : Fin n → Fin n}
    (ha : ∀ i, i ∈ A ↔ f i ∈ I) {x : B p N (2*n)} (h : stratum a b I x) (i : Fin n) :
    complement a b A f x i ≠ 0 := by
  by_cases hi : i ∈ A
  · rw [complement,if_pos hi]
    exact (no_extra a b h).2 _ ((ha i).mp hi)
  rw [complement,if_neg hi]
  exact (no_extra a b h).1 _ (mt (ha i).mpr hi)

theorem select_zero {A I : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : Function.Surjective f) (ha : ∀ i, i ∈ A ↔ f i ∈ I) (x : B p N (2*n)) :
    (fun i => select a b A x i (f i)) = 0 ↔ stratum a b I x := by
  constructor
  · intro he
    constructor
    · intro j
      obtain ⟨i,rfl⟩ := hf j
      intro hi
      simpa only [select,if_pos ((ha i).mpr hi),Pi.zero_apply] using congrFun he i
    intro j
    obtain ⟨i,rfl⟩ := hf j
    intro hi
    simpa only [select,if_neg (mt (ha i).mp hi),Pi.zero_apply] using congrFun he i
  · intro h
    funext i
    by_cases hi : i ∈ A
    · rw [select,if_pos hi]
      exact h.1 _ ((ha i).mp hi)
    rw [select,if_neg hi]
    exact h.2 _ (mt (ha i).mpr hi)

private theorem selected_count {A : Finset (Fin n)} {f : Fin n → Fin n} (hf : Distinct A f)
    (T : Finset (Fin n)) :
    ∃ I J : Finset (Fin n), I.card + J.card = T.card ∧
      ∀ x : B p N (2*n), (∀ i ∈ T, select a b A x i (f i) = 0) →
        (∀ j ∈ I, a.val x.val.1 j = 0) ∧ (∀ j ∈ J, b.val x.val.2 j = 0) := by
  let L := T.filter (· ∈ A)
  let R := T.filter (· ∉ A)
  have hL : Set.InjOn f (↑L : Set (Fin n)) := by
    intro i hi j hj he
    exact hf i j (iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2) he
  have hR : Set.InjOn f (↑R : Set (Fin n)) := by
    intro i hi j hj he
    exact hf i j (iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2) he
  refine ⟨L.image f,R.image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn hL,Finset.card_image_of_injOn hR]
    exact Finset.card_filter_add_card_filter_not (· ∈ A)
  intro x hx
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hi
    simpa only [select,if_pos hi₂] using hx i hi₁
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hi
  simpa only [select,if_neg hi₂] using hx i hi₁

theorem select_nonzero {A : Finset (Fin n)} {f : Fin n → Fin n} (hf : Distinct A f)
    (x : B p N (2*n)) (hx : dim x.val.1.val + dim x.val.2.val < 2*n) :
    (fun i => select a b A x i (f i)) ≠ 0 := by
  intro h
  obtain ⟨I,J,he,hv⟩ := selected_count a b hf Finset.univ
  obtain ⟨hi,hj⟩ := hv x (fun i _ => congrFun h i)
  have h₁ := a.bound _ _ hi
  have h₂ := b.bound _ _ hj
  rw [Finset.card_univ,Fintype.card_fin] at he
  omega

theorem select_finite {A : Finset (Fin n)} {f : Fin n → Fin n} (hf : Distinct A f)
    (i : Fin n) :
    {x : B p N (2*n) | x ∈ lower p N (2*n) (2*n-2) ∧
      ∀ j, j ≠ i → select a b A x j (f j) = 0}.Finite := by
  obtain ⟨I,J,he,hv⟩ := selected_count a b hf (Finset.univ.erase i)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at he
  refine (((a.finite I).prod (b.finite J)).preimage (f := Subtype.val)
    Subtype.val_injective.injOn).subset ?_
  intro x hx
  obtain ⟨hi,hj⟩ := hv x fun j hj => hx.2 j (Finset.mem_erase.mp hj).1
  have h₁ := a.bound _ _ hi
  have h₂ := b.bound _ _ hj
  have hs : dim x.val.1.val + dim x.val.2.val ≤ 2*n-2 := hx.1
  refine ⟨⟨?_,hi⟩,⟨?_,hj⟩⟩ <;> omega

#print axioms unique
#print axioms complement_ne
#print axioms select_zero
#print axioms select_nonzero
#print axioms select_finite

end GrossCrossings.Directional.LensPrimary46
