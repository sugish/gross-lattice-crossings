import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic levels for a fourth moment and two Gram factors

Here x,y are the exponents of the short lengths X,Y and s is the
exponent of the number of selected characters on one dyadic level.
The analytic fourth-moment bound, the uniform cancellation estimate
and the two Gram estimates are external inputs. All power statements
below refer to exponents before subpower losses.
-/

open Finset

namespace GrossCrossings.Directional.HighGram
noncomputable section

/-- The dyadic lower cutoff gives the fourth-moment bound for the
maximum on this level, at a cost of 2 in amplitude. -/
theorem dyadic_level {ι : Type*} (I : Finset ι) (d : ι → ℝ) {D M : ℝ}
    (hD : 0 ≤ D) (hi : ∀ i ∈ I, D / 2 ≤ d i)
    (hm : ∑ i ∈ I, (d i) ^ 4 ≤ M) :
    (I.card : ℝ) * (D / 2) ^ 4 ≤ M := by
  have h : ∑ _i ∈ I, (D / 2) ^ 4 ≤ ∑ i ∈ I, (d i) ^ 4 :=
    sum_le_sum fun i hii => pow_le_pow_left₀ (by positivity) (hi i hii) _
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans hm

theorem normalization :
    (1 : ℝ) / 2 - 2 * (249875 / 1000000 - 1 / 8000) = 1 / 2000 ∧
    -208 / 10000 + (1 : ℝ) / 8000 = -20675 / 1000000 ∧
    2 * (249875 / 1000000 : ℝ) < 1 / 2 ∧
    1 - 2 * (250125 / 1000000 : ℝ) = 49975 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def exponent (x y s : ℝ) : ℝ :=
  min (-(20675 / 1000000)) ((1 / 2000 - s) / 4) +
    (max 0 (s - x / 2) + max 0 (s - y / 2)) / 2

def cutoff (x y : ℝ) : ℝ :=
  min (min (x - 1 / 2000) (y - 1 / 2000)) (49925 / 100000 / 3)

/-- Allow four times the desired margin in the single-factor
inequalities, and four times the margin in the bound on 3s. -/
theorem saving {x y s δ : ℝ} (hl : x + y = 49975 / 100000)
    (hd : δ ≤ 20675 / 1000000)
    (hx : s + 4 * δ ≤ x - 1 / 2000) (hy : s + 4 * δ ≤ y - 1 / 2000)
    (hz : 3 * s + 4 * δ ≤ 49925 / 100000) :
    exponent x y s ≤ -δ := by
  unfold exponent
  have h₁ := min_le_left (-(20675 / 1000000 : ℝ)) ((1 / 2000 - s) / 4)
  have h₂ := min_le_right (-(20675 / 1000000 : ℝ)) ((1 / 2000 - s) / 4)
  rcases le_total (s - x / 2) 0 with hu | hu <;>
    rcases le_total (s - y / 2) 0 with hv | hv
  · rw [max_eq_left hu, max_eq_left hv]
    linarith
  · rw [max_eq_left hu, max_eq_right hv]
    linarith
  · rw [max_eq_right hu, max_eq_left hv]
    linarith
  · rw [max_eq_right hu, max_eq_right hv]
    linarith

/-- Exact cutoff for this particular combined estimate. -/
theorem negative_iff {x y : ℝ} (hl : x + y = 49975 / 100000)
    (hx : 125275 / 1000000 ≤ x) (hy : 125275 / 1000000 ≤ y) (s : ℝ) :
    exponent x y s < 0 ↔ s < cutoff x y := by
  unfold cutoff exponent
  simp only [lt_min_iff]
  have h₁ := le_max_left (0 : ℝ) (s - x / 2)
  have h₂ := le_max_left (0 : ℝ) (s - y / 2)
  have h₃ := le_max_right (0 : ℝ) (s - x / 2)
  have h₄ := le_max_right (0 : ℝ) (s - y / 2)
  constructor
  · intro h
    by_cases hs : s ≤ 832 / 10000
    · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    · rw [min_eq_right (by linarith : (1 / 2000 - s) / 4 ≤ -(20675 / 1000000))] at h
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨hu, hv⟩, hw⟩
    have h₅ := min_le_left (-(20675 / 1000000 : ℝ)) ((1 / 2000 - s) / 4)
    have h₆ := min_le_right (-(20675 / 1000000 : ℝ)) ((1 / 2000 - s) / 4)
    rcases le_total (s - x / 2) 0 with ha | ha <;>
      rcases le_total (s - y / 2) 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb]
      linarith
    · rw [max_eq_left ha, max_eq_right hb]
      linarith
    · rw [max_eq_right ha, max_eq_left hb]
      linarith
    · rw [max_eq_right ha, max_eq_right hb]
      linarith

/-- A fixed gap in the allowed cardinality gives a uniform margin,
also for levels on which neither Gram factor grows. -/
theorem uniform {x y s ε : ℝ} (hl : x + y = 49975 / 100000)
    (he : 0 < ε) (hs : s ≤ cutoff x y - ε) :
    let δ := min (20675 / 1000000) (ε / 4)
    0 < δ ∧ exponent x y s ≤ -δ := by
  intro δ
  have hd : δ ≤ 20675 / 1000000 := min_le_left _ _
  have hδ : δ ≤ ε / 4 := min_le_right _ _
  have h := le_sub_iff_add_le.mp hs
  unfold cutoff at h
  simp only [le_min_iff] at h
  obtain ⟨⟨hx, hy⟩, hz⟩ := h
  exact ⟨lt_min (by linarith) (by linarith),
    saving hl hd (by linarith) (by linarith) (by linarith)⟩

def block (a s : ℝ) : ℝ :=
  exponent (a - 250125 / 1000000) (749875 / 1000000 - a) s

/-- The stated savings apply to every nonempty level up to the given
size, with room for constant-factor variation of the dyadic ranges. -/
theorem endpoints (a s : ℝ) :
    (3754 / 10000 ≤ a → a ≤ 1 / 2 → s ≤ 1247 / 10000 →
      block a s ≤ -(3 / 160000)) ∧
    (3759 / 10000 ≤ a → a ≤ 1 / 2 → s ≤ 1252 / 10000 →
      block a s ≤ -(3 / 160000)) ∧
    (417075 / 1000000 ≤ a → a ≤ 582925 / 1000000 → s ≤ 1664 / 10000 →
      block a s ≤ -(1 / 80000)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hl hu hs <;> unfold block <;> apply saving <;> linarith

/-- Sharp for the displayed power bound at the three endpoints. -/
theorem endpoint_values :
    block (3754 / 10000) (1247 / 10000) = -(3 / 160000) ∧
    block (3759 / 10000) (1252 / 10000) = -(3 / 160000) ∧
    block (1 / 2) (1664 / 10000) = -(1 / 80000) := by
  norm_num [block, exponent, min_def, max_def]

end
end GrossCrossings.Directional.HighGram
