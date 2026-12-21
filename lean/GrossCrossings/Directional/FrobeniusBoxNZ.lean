import GrossCrossings.Directional.FrobeniusPivot
import GrossCrossings.Directional.FrobeniusRow
import GrossCrossings.Directional.FrobeniusNonzero
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A nonzero error in the smallest row of one Frobenius box

Section 3 of `paper/directional/pairs/frobenius-tail.md`. Select a witness
for each tuple, then count the fibres indexed by the pivot coordinate
and the residue t. No uniqueness of the integer witnesses is required.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusBoxNZ

variable {ι : Type*} [Fintype ι]

/-- A tuple is determined by its coordinates. One of them is fixed in
each fibre and costs at most one, even when the fibre is empty. -/
theorem card_by_rows [DecidableEq ι] (S : Finset (ι → ℕ)) (l : ι)
    (x : ℕ) (B : ι → ℝ) (hl : ∀ a ∈ S, a l = x)
    (hrows : ∀ i, ((S.image fun a => a i).card : ℝ) ≤ B i) :
    (S.card : ℝ) ≤ ∏ i ∈ univ.erase l, B i := by
  let U : ι → Finset ℕ := fun i => S.image fun a => a i
  have hsub : S ⊆ Fintype.piFinset (δ := fun _ : ι => ℕ) U := by
    intro a ha
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨a, ha, rfl⟩
  have hl' : U l ⊆ {x} := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact mem_singleton.mpr (hl a ha)
  have hc : ((U l).card : ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hl').trans_eq (card_singleton _)
  calc
    (S.card : ℝ) ≤ ((Fintype.piFinset (δ := fun _ : ι => ℕ) U).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ = ∏ i, ((U i).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ = (∏ i ∈ univ.erase l, ((U i).card : ℝ)) * ((U l).card : ℝ) :=
      (prod_erase_mul _ _ (mem_univ l)).symm
    _ ≤ ∏ i ∈ univ.erase l, ((U i).card : ℝ) :=
      mul_le_of_le_one_right (prod_nonneg fun _ _ => by positivity) hc
    _ ≤ ∏ i ∈ univ.erase l, B i :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => hrows i)

/-- Use a single reduced fraction for all rows of a fibre. -/
theorem card_fibre [DecidableEq ι] {q t x : ℕ} {b : ℤ} {δ : ℝ}
    (A : ι → ℝ) (l : ι) (S : Finset (ι → ℕ)) (B : (ι → ℕ) → ι → ℤ)
    (hq : 0 < q) (hmin : ∀ i, A l ≤ A i) (hAq : ∀ i, A i ≤ q)
    (hx : 0 < x) (hxA : (x : ℝ) ≤ A l) (hl : ∀ a ∈ S, a l = x)
    (hH : (t : ℤ) * x - (q : ℤ) * b ≠ 0)
    (herr : |(t : ℝ) / q * x - b| ≤ δ * x)
    (hs : ∀ a ∈ S, ∀ i, (a i : ℝ) ≤ A i ∧
      |(t : ℝ) / q * a i - (B a i : ℝ)| ≤ δ * a i) :
    (S.card : ℝ) ≤ ∏ i ∈ univ.erase l, 10 * δ * q * A i := by
  obtain ⟨z, v, hv, _, hc, hd, hsep, hbox⟩ :=
    FrobeniusPivot.pivot_for_boxes hq hx hH herr
  apply card_by_rows S l x (fun i => 10 * δ * q * A i) hl
  intro i
  let R := S.image fun a => (a i, B a i)
  have hR : ∀ p ∈ R, (p.1 : ℝ) ≤ A i ∧ |(t : ℝ) / q * p.1 - p.2| ≤ δ * p.1 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hs a ha i
  obtain ⟨hvA, hrow⟩ := hbox (A i) R (hxA.trans (hmin i)) hR
  have hcard : (S.image fun a => a i).card ≤ R.card := by
    rw [show (S.image fun a => a i) = R.image Prod.fst by
      unfold R
      rw [image_image]
      rfl]
    exact card_image_le
  exact (Nat.cast_le.mpr hcard).trans
    (FrobeniusRow.row_bound_ten R hv hc hd hvA (hAq i) hsep hrow)

/-- The absolute error used in the residue count follows from (1). -/
theorem scaled_error {q t x : ℕ} {b : ℤ} {δ m : ℝ}
    (hq : 0 < q) (hd : 0 ≤ δ) (hx : (x : ℝ) ≤ m)
    (he : |(t : ℝ) / q * x - b| ≤ δ * x) :
    |(t : ℝ) * x - (q : ℝ) * b| ≤ δ * q * m := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (t : ℝ) * x - (q : ℝ) * b = q * ((t : ℝ) / q * x - b) by
    rw [mul_sub, ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hq'.ne'],
    abs_mul, abs_of_pos hq']
  calc
    _ ≤ (q : ℝ) * (δ * m) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hx hd)) hq'.le
    _ = _ := by ring

/-- The smaller constant keeps track of the omitted pivot-row factor. -/
theorem card_box_fifth
    {q : ℕ} {δ : ℝ} (A : ι → ℝ) (l : ι) (S : Finset (ι → ℕ))
    (hq : 0 < q) (hd : 0 ≤ δ) (hA : ∀ i, 0 < A i)
    (hmin : ∀ i, A l ≤ A i) (hAq : ∀ i, A i ≤ q)
    (hs : ∀ a ∈ S, (∀ i, 0 < a i ∧ (a i : ℝ) ≤ A i) ∧
      ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ,
        (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
        ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i) :
    (S.card : ℝ) ≤ (1/5) * (10 * δ * q)^Fintype.card ι * A l * ∏ i, A i := by
  classical
  have hex : ∀ a ∈ S, ∃ t : ℕ, ∃ b : ι → ℤ, t < q ∧
      (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
      ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i := by
    intro a ha
    obtain ⟨t, _, ht, b, hn, herr⟩ := (hs a ha).2
    exact ⟨t, b, ht, hn, herr⟩
  choose! t b htb using hex
  let f : (ι → ℕ) → ℕ × ℕ := fun a => (a l, t a)
  let R := ∏ i ∈ univ.erase l, 10 * δ * q * A i
  have hR : 0 ≤ R := by
    apply prod_nonneg
    intro i _
    have hi := hA i
    positivity
  have hcount : ((S.image f).card : ℝ) ≤ 2 * δ * q * A l ^ 2 := by
    apply FrobeniusNonzero.count_pairs hq hd (hA l).le
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, hxl⟩ := (hs a ha).1 l
    obtain ⟨ht, hH, herr⟩ := htb a ha
    exact ⟨hx, hxl, ht, b a l, hH, scaled_error hq hd hxl (herr l)⟩
  have hfib : ∀ p ∈ S.image f, ((S.filter fun a => f a = p).card : ℝ) ≤ R := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, hxl⟩ := (hs a ha).1 l
    obtain ⟨_, hH, herr⟩ := htb a ha
    apply card_fibre A l _ b hq hmin hAq hx hxl _ hH (herr l)
    · intro y hy i
      obtain ⟨hys, he⟩ := mem_filter.mp hy
      have ht : t y = t a := congrArg Prod.snd he
      rw [← ht]
      exact ⟨((hs y hys).1 i).2, (htb y hys).2.2 i⟩
    · intro y hy
      exact congrArg Prod.fst (mem_filter.mp hy).2
  have hm : Set.MapsTo f ↑S ↑(S.image f) := fun a ha => mem_image.mpr ⟨a, ha, rfl⟩
  have heq : R * (10 * δ * q * A l) =
      (10 * δ * q)^Fintype.card ι * ∏ i, A i := by
    unfold R
    rw [prod_erase_mul _ (fun i => 10 * δ * q * A i) (mem_univ l),
      prod_mul_distrib, prod_const, card_univ]
  calc
    (S.card : ℝ) = ∑ p ∈ S.image f, ((S.filter fun a => f a = p).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    _ ≤ ∑ _p ∈ S.image f, R := sum_le_sum hfib
    _ = ((S.image f).card : ℝ) * R := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * δ * q * A l ^ 2 * R := mul_le_mul_of_nonneg_right hcount hR
    _ = (1/5) * (R * (10 * δ * q * A l)) * A l := by ring
    _ = _ := by rw [heq]; ring

/-- A single nonzero-error box in the normalization of Section 3. -/
theorem card_box
    {q : ℕ} {δ : ℝ} (A : ι → ℝ) (l : ι) (S : Finset (ι → ℕ))
    (hq : 0 < q) (hd : 0 ≤ δ) (hA : ∀ i, 0 < A i)
    (hmin : ∀ i, A l ≤ A i) (hAq : ∀ i, A i ≤ q)
    (hs : ∀ a ∈ S, (∀ i, 0 < a i ∧ (a i : ℝ) ≤ A i) ∧
      ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ,
        (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
        ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i) :
    (S.card : ℝ) ≤ 2 * (10 * δ * q)^Fintype.card ι * A l * ∏ i, A i := by
  have hprod : 0 ≤ ∏ i, A i := prod_nonneg fun i _ => (hA i).le
  have hl := hA l
  refine (card_box_fifth A l S hq hd hA hmin hAq hs).trans ?_
  gcongr
  norm_num

end GrossCrossings.Directional.FrobeniusBoxNZ
