import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Powers in the short Mellin band

The variables d, f, u, s and τ stand for the exponents of d, f, U,
the size of a dyadic level and the length of the band. Here δ = 1/2 - u
at the exponent scale. The analytic moment estimates are inputs.
-/

namespace GrossCrossings.Directional.HighMellin
noncomputable section

theorem normalization (c δ s : ℝ) :
    1 + c + 249875 / 1000000 - 1 / 2 - (c + 2 * (249875 / 1000000)) -
      250125 / 1000000 = 0 ∧
    7 * s / 8 + (1 / 2 - 4 * (1 / 2 - δ)) / 8 =
      7 * s / 8 - 3 / 16 + δ / 2 := by
  constructor <;> linarith

/-- The completed polynomial in (2), before letting ε tend to zero. -/
theorem eighth {d f u ε : ℝ} (hd : 0 ≤ d) (hq : d + f ≤ 1 / 2)
    (hu : 3754 / 10000 ≤ u) (he : 0 ≤ ε) :
    let n := ε + d + f - u
    4 * (d + f - u) ≤ 4984 / 10000 ∧
    max f (4 * n) + 4 * n - 8 * d - 4 * f ≤ 8 * ε + 1 / 2 - 4 * u := by
  dsimp
  rw [max_add, ← max_sub_sub_right, ← max_sub_sub_right, max_le_iff]
  exact ⟨by linarith, by constructor <;> linarith⟩

def level (δ s : ℝ) : ℝ :=
  min (-(20675 / 1000000)) (1 / 8000 - s / 4) +
    min δ (max 0 (7 * s / 8 - 3 / 16 + δ / 2)) / 2

def off (δ s : ℝ) : ℝ :=
  1 / 8000 - s / 4 + min (δ / 2) (7 * s / 16 - 3 / 32 + δ / 4)

def peak (δ : ℝ) : ℝ := 1 / 8000 + 5 * δ / 14 - 3 / 56
def envelope (δ : ℝ) : ℝ := max (-(20675 / 1000000)) (peak δ)
def height (δ τ : ℝ) : ℝ := τ / 2 + max 0 (τ - δ) / 2

/-- The two lines intersect at the unique maximum of the off-diagonal bound. -/
theorem crossover (δ s : ℝ) :
    off δ s ≤ peak δ ∧ (off δ s = peak δ ↔ s = (3 / 2 + 4 * δ) / 7) := by
  unfold off peak
  rcases le_total (δ / 2) (7 * s / 16 - 3 / 32 + δ / 4) with h | h
  · rw [min_eq_left h]
    exact ⟨by linarith, by constructor <;> intro h' <;> linarith⟩
  · rw [min_eq_right h]
    exact ⟨by linarith, by constructor <;> intro h' <;> linarith⟩

/-- From the full minimum in (3) and the two bounds for the input
on a dyadic level to the maximum of the two powers in (4). -/
theorem weighted (δ s : ℝ) : level δ s ≤ envelope δ := by
  have h₁ := min_le_left (-(20675 / 1000000 : ℝ)) (1 / 8000 - s / 4)
  have h₂ := min_le_right (-(20675 / 1000000 : ℝ)) (1 / 8000 - s / 4)
  unfold level envelope
  rcases le_total (7 * s / 8 - 3 / 16 + δ / 2) 0 with h | h
  · rw [max_eq_left h]
    exact le_max_of_le_left (by linarith [min_le_right δ 0])
  · rw [max_eq_right h]
    apply le_max_of_le_right
    apply le_trans _ (crossover δ s).1
    unfold off
    rcases le_total δ (7 * s / 8 - 3 / 16 + δ / 2) with hδ | hδ
    · rw [min_eq_left hδ, min_eq_left (by linarith : δ / 2 ≤ 7 * s / 16 - 3 / 32 + δ / 4)]
      linarith
    · rw [min_eq_right hδ, min_eq_right (by linarith : 7 * s / 16 - 3 / 32 + δ / 4 ≤ δ / 2)]
      linarith

private theorem bound {δ τ d : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ τ) (hd : δ ≤ d) :
    envelope δ + height δ τ ≤
      max (-(20675 / 1000000) + τ) (peak d + τ / 2) := by
  unfold envelope peak height
  rw [max_add, max_le_iff]
  rcases le_total (τ - δ) 0 with h | h
  · rw [max_eq_left h]
    constructor
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · rw [max_eq_right h]
    exact ⟨le_max_of_le_left (by linarith), le_max_of_le_left (by linarith)⟩

theorem bands {δ τ : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ τ) :
    (δ ≤ 1246 / 10000 → τ ≤ 175 / 10000 → envelope δ + height δ τ ≤ -(11 / 56000)) ∧
    (δ ≤ 1241 / 10000 → τ ≤ 18 / 1000 → envelope δ + height δ τ ≤ -(1 / 8000)) ∧
    (δ ≤ 1246 / 10000 → τ ≤ 247 / 14000 → envelope δ + height δ τ ≤ -(1 / 8000)) ∧
    (δ ≤ 1246 / 10000 → τ < 501 / 28000 → envelope δ + height δ τ < 0) ∧
    (δ ≤ 1241 / 10000 → τ < 73 / 4000 → envelope δ + height δ τ < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hd hτ
  all_goals
    have h := bound hδ ht hd
    unfold peak at h
  · exact h.trans (max_le (by linarith) (by linarith))
  · exact h.trans (max_le (by linarith) (by linarith))
  · exact h.trans (max_le (by linarith) (by linarith))
  · exact lt_of_le_of_lt h (max_lt (by linarith) (by linarith))
  · exact lt_of_le_of_lt h (max_lt (by linarith) (by linarith))

theorem endpoint_values :
    envelope (1246 / 10000) + height (1246 / 10000) (175 / 10000) = -(11 / 56000) ∧
    envelope (1241 / 10000) + height (1241 / 10000) (18 / 1000) = -(1 / 8000) ∧
    envelope (1246 / 10000) + height (1246 / 10000) (247 / 14000) = -(1 / 8000) ∧
    envelope (1246 / 10000) + height (1246 / 10000) (501 / 28000) = 0 ∧
    envelope (1241 / 10000) + height (1241 / 10000) (73 / 4000) = 0 := by
  norm_num [envelope, peak, height, max_def]

end
end GrossCrossings.Directional.HighMellin
