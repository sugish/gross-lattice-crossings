import GrossCrossings.Directional.HighGram

/-!
# Fourth moments for packets of twists

Here x,y are the exponents of the two interval lengths. The exponent of the
actual level size is s, that of the packet count is k, and that of the
common modulus is z. The analytic inputs are the fourth moment in HighGram
and the two alternatives for the Gram losses. Only the latter losses may
use k + z/2 in place of s. Everything is before subpower losses.
-/

namespace GrossCrossings.Directional.HighPacket
open GrossCrossings.Directional
noncomputable section

def loss (x s : ℝ) : ℝ := max 0 (s - x / 2)

theorem loss_min (x s b : ℝ) :
    min (loss x s) (loss x b) = loss x (min s b) := by
  unfold loss
  rcases le_total s b with h | h
  · rw [min_eq_left h, min_eq_left (max_le_max le_rfl (by linarith))]
  · rw [min_eq_right h, min_eq_right (max_le_max le_rfl (by linarith))]

/-- b = k + z/2. The fourth moment uses the true size, even if s > b. -/
def exponent (x y s b : ℝ) : ℝ :=
  min (-(20675 / 1000000)) ((1 / 2000 - s) / 4) +
    (min (loss x s) (loss x b) + min (loss y s) (loss y b)) / 2

private theorem amplitude (s : ℝ) :
    min (-(20675 / 1000000)) ((1 / 2000 - s) / 4) =
      -(20675 / 1000000) - max 0 (s - 832 / 10000) / 4 := by
  rcases le_total s (832 / 10000) with h | h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    linarith

/-- The extra gain can be strict for large levels. -/
theorem exact_gain (x y s b : ℝ) :
    exponent x y s b = HighGram.exponent x y (min s b) -
      (max 0 (s - 832 / 10000) - max 0 (min s b - 832 / 10000)) / 4 := by
  unfold exponent HighGram.exponent
  rw [loss_min, loss_min, amplitude, amplitude]
  unfold loss
  linarith

theorem worst_bound (x y s b : ℝ) :
    exponent x y s b ≤ HighGram.exponent x y (min s b) := by
  rw [exact_gain]
  have h : max 0 (min s b - 832 / 10000) ≤ max 0 (s - 832 / 10000) :=
    max_le_max le_rfl (sub_le_sub_right (min_le_left _ _) _)
  linarith

/-- Exact uniform threshold of this estimate. The intermediate level s = b
lies in the allowed cardinality range, whether or not it occurs in a row. -/
theorem uniform_iff {x y k z : ℝ} (hl : x + y = 49975 / 100000)
    (hx : 125275 / 1000000 ≤ x) (hy : 125275 / 1000000 ≤ y)
    (hk : 0 ≤ k) (hz : 0 ≤ z) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ k + z →
      exponent x y s (k + z / 2) ≤ -δ) ↔ k + z / 2 < HighGram.cutoff x y := by
  constructor
  · rintro ⟨δ, hd, hs⟩
    have h := hs (k + z / 2) (by linarith) (by linarith)
    rw [exact_gain, min_self] at h
    apply (HighGram.negative_iff hl hx hy _).mp
    linarith
  · intro h
    let ε := HighGram.cutoff x y - (k + z / 2)
    have he : 0 < ε := sub_pos.mpr h
    refine ⟨min (20675 / 1000000) (ε / 4), lt_min (by linarith) (by linarith), ?_⟩
    intro s _ _
    have hs : min s (k + z / 2) ≤ HighGram.cutoff x y - ε := by
      unfold ε
      rw [sub_sub_cancel]
      exact min_le_right _ _
    exact (worst_bound _ _ _ _).trans (HighGram.uniform hl he hs).2

def block (a s k z : ℝ) : ℝ :=
  exponent (a - 250125 / 1000000) (749875 / 1000000 - a) s (k + z / 2)

/-- Each independent bound on s or on k + z/2 suffices. -/
theorem endpoints (a s k z : ℝ) :
    (3754 / 10000 ≤ a → a ≤ 1 / 2 → s ≤ 1247 / 10000 ∨ k + z / 2 ≤ 1247 / 10000 →
      block a s k z ≤ -(3 / 160000)) ∧
    (3759 / 10000 ≤ a → a ≤ 1 / 2 → s ≤ 1252 / 10000 ∨ k + z / 2 ≤ 1252 / 10000 →
      block a s k z ≤ -(3 / 160000)) ∧
    (417075 / 1000000 ≤ a → a ≤ 582925 / 1000000 →
      s ≤ 1664 / 10000 ∨ k + z / 2 ≤ 1664 / 10000 →
      block a s k z ≤ -(1 / 80000)) := by
  obtain ⟨h₀, h₁, h₂⟩ := HighGram.endpoints a (min s (k + z / 2))
  have h : block a s k z ≤ HighGram.block a (min s (k + z / 2)) := worst_bound _ _ _ _
  refine ⟨?_, ?_, ?_⟩ <;> intro hl hu hs
  · exact h.trans (h₀ hl hu (min_le_iff.mpr hs))
  · exact h.trans (h₁ hl hu (min_le_iff.mpr hs))
  · exact h.trans (h₂ hl hu (min_le_iff.mpr hs))

/-- Check both moduli against the short lengths, the cap, the full
cardinality, and the exponent at that cardinality. -/
theorem examples :
    (let a : ℝ := 1 / 2
     let k : ℝ := 415 / 10000
     let z : ℝ := 2498 / 10000
     z < min (a - 250125 / 1000000) (749875 / 1000000 - a) ∧
     k + z / 2 = 1664 / 10000 ∧ k + z = 2913 / 10000 ∧
     block a (k + z) k z = -(312375 / 10000000)) ∧
    (let a : ℝ := 3759 / 10000
     let k : ℝ := 623 / 10000
     let z : ℝ := 1256 / 10000
     z < min (a - 250125 / 1000000) (749875 / 1000000 - a) ∧
     k + z / 2 = 1251 / 10000 ∧ k + z = 1879 / 10000 ∧
     block a (k + z) k z = -(1574375 / 100000000)) := by
  norm_num [block, exponent, loss, min_def, max_def]

end
end GrossCrossings.Directional.HighPacket
