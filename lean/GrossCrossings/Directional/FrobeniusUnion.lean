import GrossCrossings.Directional.FrobeniusBudget
import GrossCrossings.Directional.FrobeniusShort
import GrossCrossings.Directional.FrobeniusNonzeroNorm
import GrossCrossings.Directional.FrobeniusZeroNorm
import GrossCrossings.Directional.FrobeniusWeight
import GrossCrossings.Directional.FrobeniusBoxSum

/-!
# The two kinds of witnesses in one dyadic box

Select one smallest coordinate of the box, allowing ties. An error
at that coordinate costs a factor of its side length. A zero error
allows a second count, restricted to the support of the gcd weight.
These sets can overlap. Only a union bound is used.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusUnion

open FrobeniusWitness FrobeniusDyadic FrobeniusBudget FrobeniusSupport
  FrobeniusBoxSum

variable {ι : Type*} [Fintype ι] {q : ℕ} {R Y : ℝ}

private theorem in_one_box (hn : 2 ≤ Fintype.card ι) (hq : 1 < q)
    (hR : 0 < R) (hy : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι)
    (j : ι → ℕ) (a : ι → ℕ) (ha : a ∈ inBox q (tail ι q R) j) :
    ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ, ∀ i,
      |(t : ℝ) / q * a i - (b i : ℝ)| ≤ delta q Y j * a i := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ha', hx⟩ := mem_inBox.mp ha
  obtain ⟨⟨ha₀, hp⟩, hz⟩ := mem_tail.mp ha'
  have hd := delta_pos (by omega : 0 < q) hy j
  have hc := c_pos (by omega : 0 < Fintype.card ι)
  have hv := budget_lt_f hn hq hR hy hY hx hz
  have hh := FrobeniusShort.at_threshold hp hq (fun i => (ha₀ i).1)
    (fun i => (ha₀ i).2) (div_pos hc hd) hv.le
  change ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ, ∀ i,
    |(t : ℝ) / q * a i - (b i : ℝ)| ≤
      c (Fintype.card ι) / (c (Fintype.card ι) / delta q Y j) * a i at hh
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne'] at hh
  exact hh

/-- Cost of a single cell. Multipliers need not be unique. -/
theorem box_le (hn : 2 ≤ Fintype.card ι) (hq : 1 < q)
    (hR : 0 < R) (hy : 0 < Y)
    (hY : R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
      (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι)
    (j : ι → ℕ) :
    ((inBox q (tail ι q R) j).card : ℝ) ≤
      2 * 10 ^ Fintype.card ι * Y ^ Fintype.card ι * q * (1 / 2 ^ peak j) +
      ∑ t ∈ range q, 10 ^ Fintype.card ι * Y ^ Fintype.card ι * W Y (q.gcd t) j := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hl, -⟩ := exists_shortest_side q j
  have hpeak : peak j = j l := le_antisymm (Finset.sup_le fun i _ => hl i) (le_peak j l)
  let S := inBox q (tail ι q R) j
  let d := delta q Y j
  let A := S.filter fun a => ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ,
    (t : ℤ) * a l - (q : ℤ) * b l ≠ 0 ∧
    ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ d * a i
  let B := fun t => S.filter fun a => 1 ≤ t ∧ FrobeniusZero.Witness q t d l a
  have hq₀ : 0 < q := by omega
  have hd := delta_pos hq₀ hy j
  have he : J Y j = d * (q : ℝ)^2 :=
    (div_mul_cancel₀ _ (by positivity : (q : ℝ)^2 ≠ 0)).symm
  have hpow := J_pow (by omega : Fintype.card ι ≠ 0) Y j
  have hcover : S ⊆ A ∪ (range q).biUnion B := by
    intro a ha
    obtain ⟨t, ht, hq', b, hb⟩ := in_one_box hn hq hR hy hY j a ha
    rw [mem_union, mem_biUnion]
    by_cases hz : (t : ℤ) * a l - (q : ℤ) * b l = 0
    · exact Or.inr ⟨t, mem_range.mpr hq', mem_filter.mpr ⟨ha, ht, b, hz, hb⟩⟩
    · exact Or.inl (mem_filter.mpr ⟨ha, t, ht, hq', b, hz, hb⟩)
  have hcount : S.card ≤ A.card + ∑ t ∈ range q, (B t).card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcount).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, hpeak]
  refine add_le_add (FrobeniusNonzeroNorm.card_in_box j l A hq₀ hd.le hl hy
    (he ▸ hpow) ?_) (sum_le_sum ?_)
  · intro a ha
    have hm := mem_filter.mp ha
    exact ⟨(mem_inBox.mp hm.1).2, hm.2⟩
  intro t ht
  by_cases hbt : (B t).Nonempty
  · obtain ⟨a, ha⟩ := hbt
    have ht₁ := (mem_filter.mp ha).2.1
    have hb := FrobeniusZeroNorm.dyadic_box (ℓ := l) ht₁ (mem_range.mp ht) hd
      (fun _ => rfl) (side_le_q q j) hl hy he hpow hn (B t) (by
        intro x hx
        obtain ⟨hm, _, hw⟩ := mem_filter.mp hx
        obtain ⟨hs, hi⟩ := mem_inBox.mp hm
        obtain ⟨⟨hp, hpr⟩, _⟩ := mem_tail.mp hs
        exact ⟨hpr, fun i => ⟨(hp i).1, (hi i).2⟩, hw⟩)
    obtain ⟨hb₁, hb₂⟩ := hb.2 ⟨a, ha⟩
    rw [W_eq hb₁ hb₂, ← mul_div_assoc]
    exact hb.1
  · rw [not_nonempty_iff_eq_empty.mp hbt, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (W_nonneg hy.le _ _)

end GrossCrossings.Directional.FrobeniusUnion
