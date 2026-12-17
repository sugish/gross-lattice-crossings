import GrossCrossings.Directional.StripConductor

/-!
# Exponent check for the shifted character bound

Retain the exponents of X, Y and H from StripConductor. The input
is the squared relative bound P^0.00025 (K²/g + K/X) (1 + g/Y)
up to subpower losses, where g = P^b and K = g/H.
-/

open GrossCrossings.Directional.StripConductor

namespace GrossCrossings.Directional.StripShift
noncomputable section

def squared (a b : ℝ) : ℝ :=
  let k := b - height
  1 / 4000 + max (2 * k - b) (k - x a) + max 0 (b - y a)

/-- Expanding both factors gives four exponents. -/
theorem expansion (a b : ℝ) :
    squared a b =
      max (max (b - 49950 / 100000) (b - a + 50 / 100000))
        (max (2 * b + a - 1249375 / 1000000) (2 * b - 749375 / 1000000)) := by
  dsimp only [squared, height, x, y]
  rw [add_max, add_max, add_zero, ← max_add_add_right]
  congr 2 <;> linarith

/-- Exact threshold for this bound, and the exact worst exponent at
the proposed cutoff. The saving here is for the squared error. -/
theorem shift_cutoff {a : ℝ} (hl : 3754 / 10000 ≤ a) (hu : a ≤ 1 / 2) :
    (∀ b : ℝ, squared a b < 0 ↔ b < 3746875 / 10000000) ∧
    (∀ b : ℝ, b ≤ 3745 / 10000 → squared a b ≤ -(375 / 1000000)) ∧
    squared a (3745 / 10000) = -(375 / 1000000) := by
  have h : ∀ b : ℝ, b ≤ 3745 / 10000 → squared a b ≤ -(375 / 1000000) := by
    intro b hb
    rw [expansion]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  refine ⟨?_, h, le_antisymm (h _ le_rfl) ?_⟩
  · intro b
    rw [expansion]
    simp only [max_lt_iff]
    constructor
    · rintro ⟨_, _, h₄⟩
      linarith
    · intro hb
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [expansion]
    exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- In the notation of (3), the bracket excludes the square of the
outer factor. At b = 0.3745 the second term controls it exactly. -/
theorem bracket {a : ℝ} (hl : 3754 / 10000 ≤ a) (hu : a ≤ 1 / 2) :
    x a + y a = 2 * height ∧ height ≤ y a ∧
    (∀ b : ℝ, squared a b - 1 / 4000 ≤
      max (b - 37515 / 100000) (2 * b - 749625 / 1000000)) ∧
    squared a (3745 / 10000) / 2 = -(1875 / 10000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold x y height
    linarith
  · unfold y height
    linarith
  · intro b
    rw [expansion, sub_le_iff_le_add]
    have h₁ := le_max_left (b - 37515 / 100000) (2 * b - 749625 / 1000000)
    have h₂ := le_max_right (b - 37515 / 100000) (2 * b - 749625 / 1000000)
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  · rw [(shift_cutoff hl hu).2.2]
    norm_num

end
end GrossCrossings.Directional.StripShift
