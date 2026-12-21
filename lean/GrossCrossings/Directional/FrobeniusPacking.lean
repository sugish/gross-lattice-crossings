import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Packing a separated set in a coordinate box

A finite grid of half-open boxes suffices. Neither an ambient measure nor
a metric-space structure on the index set of the points is required.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusPacking

variable {α ι : Type*} [Fintype ι]

/-- If the open box has side `M * δ`, it meets at most `M ^ n` points at
pairwise sup-norm distance at least `δ`. The origin of each axis is arbitrary. -/
theorem grid_card (M : ℕ) (s : Finset α) (Φ : α → ι → ℝ) (lo : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → ∃ i, δ ≤ |Φ t i - Φ u i|)
    (hbox : ∀ t ∈ s, ∀ i, lo i ≤ Φ t i ∧ Φ t i < lo i + M * δ) :
    s.card ≤ M ^ Fintype.card ι := by
  classical
  let c (t : α) (i : ι) : ℕ := ⌊(Φ t i - lo i) / δ⌋₊
  have hlow (t : α) (ht : t ∈ s) (i : ι) :
      (c t i : ℝ) * δ ≤ Φ t i - lo i :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hbox t ht i).1) hδ.le))
  have hupp (t : α) (i : ι) : Φ t i - lo i < ((c t i : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hin : Set.MapsTo c ↑s ↑(Fintype.piFinset (fun _ : ι => range M)) := by
    intro t ht
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    have hh : (c t i : ℝ) * δ < M * δ := by linarith [hlow t ht i, (hbox t ht i).2]
    exact_mod_cast (mul_lt_mul_iff_left₀ hδ).mp hh
  have hinj : Set.InjOn c ↑s := by
    intro t ht u hu he
    by_contra h
    obtain ⟨i, hi⟩ := hsep t ht u hu h
    have htlo := hlow t ht i
    have hthi := hupp t i
    rw [he] at htlo hthi
    apply hi.not_gt
    rw [abs_lt]
    constructor <;> linarith [hlow u hu i, hupp u i]
  simpa only [Fintype.card_piFinset, card_range, prod_const, card_univ] using
    card_le_card_of_injOn c hin hinj

/-- A dyadic packing bound for the Fourier shell, valid also for its whole open ball. -/
theorem packing_card (j : ℕ) (s : Finset α) (Φ : α → ι → ℝ)
    (hsep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → ∃ i, 50 < |Φ t i - Φ u i|)
    (hbound : ∀ t ∈ s, ∀ i, |Φ t i| < 50 * 2 ^ (j + 1)) :
    s.card ≤ (2 ^ (j + 2)) ^ Fintype.card ι := by
  apply grid_card _ s Φ (fun _ => -(50 * 2 ^ (j + 1))) (δ := 50) (by norm_num)
  · intro t ht u hu h
    obtain ⟨i, hi⟩ := hsep t ht u hu h
    exact ⟨i, hi.le⟩
  · intro t ht i
    obtain ⟨hl, hh⟩ := abs_lt.mp (hbound t ht i)
    refine ⟨hl.le, ?_⟩
    push_cast
    rw [pow_succ (2 : ℝ) (j + 1)]
    linarith

end GrossCrossings.Directional.FrobeniusPacking
