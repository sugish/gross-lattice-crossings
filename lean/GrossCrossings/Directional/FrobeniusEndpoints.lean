import GrossCrossings.Directional.FrobeniusWitness

/-!
# Exact finite endpoints of a strict tail

This proves the finite maximum formula for the Frobenius constant in
`paper/directional/pairs/frobenius-endpoints.md`. Indexing the sample
before measuring it preserves the multiplicity of every tie.
-/

open Finset Filter Topology
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusEndpoints

noncomputable section

variable {α : Type*} {S : Finset α} {z : α → ℝ} {n : ℕ} {u : ℝ}

/-- The strict weighted tail for an indexed sample. -/
def strictTail (S : Finset α) (z : α → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  u^n * (S.filter fun i => u < z i).card / S.card

/-- At a left limit, all observations tied at the threshold count. -/
def leftValue (S : Finset α) (z : α → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  u^n * (S.filter fun i => u ≤ z i).card / S.card

/-- The filter stabilizes on a left neighborhood because the sample is finite. -/
theorem strictTail_left (S : Finset α) (z : α → ℝ) (n : ℕ) (u : ℝ) :
    Tendsto (strictTail S z n) (𝓝[<] u) (𝓝 (leftValue S z n u)) := by
  have h : ∀ᶠ R in 𝓝[<] u, ∀ i ∈ S, R < z i ↔ u ≤ z i := by
    apply (eventually_all_finset S).mpr
    intro i _
    by_cases hi : u ≤ z i
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact iff_of_true (lt_of_lt_of_le hR hi) hi
    · filter_upwards [(eventually_gt_nhds (lt_of_not_ge hi)).filter_mono
        nhdsWithin_le_nhds] with R hR
      exact iff_of_false hR.not_gt hi
  have hc : Tendsto (fun R : ℝ => R^n * (S.filter fun i => u ≤ z i).card / S.card)
      (𝓝[<] u) (𝓝 (leftValue S z n u)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact ((tendsto_id.pow n).mul_const _).div_const _
  apply hc.congr'
  filter_upwards [h] with R hR
  rw [strictTail, filter_congr hR]

private theorem strictTail_le (hS : S.Nonempty) (hz : ∀ i ∈ S, 0 ≤ z i) (n : ℕ)
    (hu : 0 < u) :
    strictTail S z n u ≤ S.sup' hS (fun i => leftValue S z n (z i)) := by
  by_cases h : (S.filter fun i => u < z i).Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image _ z h
    obtain ⟨hiS, hui⟩ := mem_filter.mp hi
    refine le_trans ?_ (le_sup' (fun j => leftValue S z n (z j)) hiS)
    have he : (S.filter fun j => u < z j) = (S.filter fun j => z i ≤ z j) := by
      apply filter_congr
      intro j hj
      exact ⟨fun huj => hmin j (mem_filter.mpr ⟨hj, huj⟩), fun hij => hui.trans_le hij⟩
    rw [strictTail, leftValue, he]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hui.le _) (by positivity))
      (by positivity)
  · obtain ⟨i, hi⟩ := hS
    refine le_trans ?_ (le_sup' (fun j => leftValue S z n (z j)) hi)
    have := hz i hi
    rw [strictTail, not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero,
      mul_zero, zero_div, leftValue]
    positivity

/-- The strict-tail supremum is the maximum of left limits at sample values.
When the exponent is positive, zero-valued observations cause no exception. -/
theorem sSup_strictTail_eq (hS : S.Nonempty) (hz : ∀ i ∈ S, 0 ≤ z i) (hn : 0 < n) :
    sSup (strictTail S z n '' Set.Ioi 0) =
      S.sup' hS (fun i => leftValue S z n (z i)) := by
  have hb : ∀ x ∈ strictTail S z n '' Set.Ioi 0,
      x ≤ S.sup' hS (fun i => leftValue S z n (z i)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact strictTail_le hS hz n hu
  have hbd : BddAbove (strictTail S z n '' Set.Ioi 0) := ⟨_, hb⟩
  apply le_antisymm (csSup_le (Set.nonempty_Ioi.image _) hb)
  apply sup'_le
  intro i hi
  rcases (hz i hi).eq_or_lt with he | hp
  · rw [leftValue, ← he, zero_pow hn.ne', zero_mul, zero_div]
    exact le_trans (by unfold strictTail; positivity)
      (le_csSup hbd ⟨1, (zero_lt_one : (0 : ℝ) < 1), rfl⟩)
  · apply le_of_tendsto (strictTail_left S z n (z i))
    filter_upwards [(eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds] with R hR
    exact le_csSup hbd ⟨R, hR, rfl⟩

variable (ι : Type*) [Fintype ι] [Nonempty ι] {q : ℕ}

/-- Exact finite maximum for the fixed-coordinate sample in Theorem A. -/
theorem C_eq_sup_left (hq : 0 < q) :
    C ι q = (sample ι q).sup' (card_pos.mp (sample_card_pos ι hq))
      (fun a => leftValue (sample ι q) (fun b => Z b q) (Fintype.card ι) (Z a q)) :=
  sSup_strictTail_eq (card_pos.mp (sample_card_pos ι hq))
    (fun a _ => Z_nonneg a q) Fintype.card_pos

/-- The powered observation used by the exact integer and fraction checks. -/
def atom {ι : Type*} [Fintype ι] (a : ι → ℕ) (q : ℕ) : ℝ :=
  (f a q : ℝ) ^ Fintype.card ι / ((q : ℝ) * ∏ i, (a i : ℝ))

/-- No extraction of real roots is needed in the finite maximum. -/
theorem C_eq_sup_atom (hq : 0 < q) :
    C ι q = (sample ι q).sup' (card_pos.mp (sample_card_pos ι hq))
      (fun a => atom a q * ((sample ι q).filter fun b => atom a q ≤ atom b q).card /
        (sample ι q).card) := by
  have hn : Fintype.card ι ≠ 0 := Fintype.card_pos.ne'
  rw [C_eq_sup_left ι hq]
  apply sup'_congr _ rfl
  intro a _
  have he : ((sample ι q).filter fun b => Z a q ≤ Z b q) =
      ((sample ι q).filter fun b => atom a q ≤ atom b q) := by
    apply filter_congr
    intro b _
    rw [← pow_le_pow_iff_left₀ (Z_nonneg a q) (Z_nonneg b q) hn,
      Z_pow a q hn, Z_pow b q hn]
    rfl
  rw [leftValue, he, Z_pow a q hn]
  rfl

end

end GrossCrossings.Directional.FrobeniusEndpoints
