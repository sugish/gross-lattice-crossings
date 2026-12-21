import GrossCrossings.Directional.FrobeniusSeries
import GrossCrossings.Directional.FrobeniusPacking

/-!
# From separation and coordinate decay to a strict mass bound

Choosing a coordinate attaining the sup norm puts every point into a
unique half-open shell. The count uses all coordinates simultaneously,
while the weight estimate needs only the chosen coordinate.
-/

namespace GrossCrossings.Directional.FrobeniusRadius

open Finset FrobeniusSeries FrobeniusPacking

variable {α ι : Type*} [Fintype ι] [Nonempty ι]

/-- The bound is uniform over finite configurations and includes a
dimension-dependent saving. The weights need no lower bound. -/
theorem radius_upper (s : Finset α) (Φ : α → ι → ℝ) (w : α → ℝ)
    (hsep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → ∃ i, 50 < |Φ t i - Φ u i|)
    (hfar : ∀ t ∈ s, ∃ i, 50 < |Φ t i|)
    (hw : ∀ t ∈ s, ∀ i, ∀ R : ℝ, 0 < R → R ≤ |Φ t i| →
      w t ≤ (1 / (2 * R)) ^ (Fintype.card ι + 2)) :
    (∑ t ∈ s, w t) < (1/25 : ℝ) ^ Fintype.card ι / 7500 := by
  have max_coord (t : s) : ∃ i : ι, ∀ k, |Φ t k| ≤ |Φ t i| := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun k => |Φ t k|) univ_nonempty
    exact ⟨i, fun k => hi k (mem_univ _)⟩
  choose i hi using max_coord
  let ρ : s → ℝ := fun t => |Φ t (i t)|
  rw [← sum_coe_sort s w]
  apply weighted_upper (Fintype.card ι) (fun t : s => w t) ρ
  · intro t
    obtain ⟨k, hk⟩ := hfar t t.property
    exact hk.le.trans (hi t k)
  · intro j
    apply packing_card j (shell ρ j) (fun t : s => Φ t)
    · intro t _ u _ htu
      exact hsep t t.property u u.property (fun h => htu (Subtype.ext h))
    · intro t ht k
      exact lt_of_le_of_lt (hi t k) (mem_shell.mp ht).2
  · intro j t ht
    exact hw t t.property (i t) _ (by positivity) (mem_shell.mp ht).1

/-- The total contribution from a separated set outside the central box
is strictly smaller than one. -/
theorem radius_lt_one (s : Finset α) (Φ : α → ι → ℝ) (w : α → ℝ)
    (hsep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → ∃ i, 50 < |Φ t i - Φ u i|)
    (hfar : ∀ t ∈ s, ∃ i, 50 < |Φ t i|)
    (hw : ∀ t ∈ s, ∀ i, ∀ R : ℝ, 0 < R → R ≤ |Φ t i| →
      w t ≤ (1 / (2 * R)) ^ (Fintype.card ι + 2)) :
    ∑ t ∈ s, w t < 1 := by
  refine (radius_upper s Φ w hsep hfar hw).trans ?_
  have h : (1/25 : ℝ) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

end GrossCrossings.Directional.FrobeniusRadius
