import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponent margins in the conductor-of-the-square estimate

Use U = P^a, V = P/U and g = P^b. The factors X and Y have
exponents x and y, and the normalizing factor cᵣ H has exponent mass.
The range a ≤ 0.55 is deliberately wider than the range ending at
√(2P), to avoid suppressing a constant at the balanced endpoint.
The character bounds and the orthogonality estimates are inputs.
-/

namespace GrossCrossings.Directional.StripConductor
noncomputable section

def x (a : ℝ) : ℝ := a - 250125 / 1000000
def y (a : ℝ) : ℝ := 1 - a - 250125 / 1000000
def height : ℝ := 249875 / 1000000
def mass : ℝ := 24975 / 100000

/-- The four exponents from expanding the square-root factor, starting
from a relative numerator with exponent e. -/
def four (a b e : ℝ) : ℝ :=
  max (max e (e + (b - x a) / 2))
    (max (e + (b - y a) / 2) (e + (b - x a) / 2 + (b - y a) / 2))

theorem expansion (a b e : ℝ) :
    four a b e = e + (max 0 (b - x a) + max 0 (b - y a)) / 2 := by
  unfold four
  rcases le_total (b - x a) 0 with hx | hx <;>
    rcases le_total (b - y a) 0 with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, max_eq_left (show e + (b - x a) / 2 ≤ e by linarith),
      max_eq_left (show e + (b - x a) / 2 + (b - y a) / 2 ≤ e + (b - y a) / 2 by linarith),
      max_eq_left (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, max_eq_left (show e + (b - x a) / 2 ≤ e by linarith),
      max_eq_left (show e + (b - x a) / 2 + (b - y a) / 2 ≤ e + (b - y a) / 2 by linarith),
      max_eq_right (by linarith)]
    linarith
  · rw [max_eq_right hx, max_eq_left hy, max_eq_right (show e ≤ e + (b - x a) / 2 by linarith),
      max_eq_right (show e + (b - y a) / 2 ≤ e + (b - x a) / 2 + (b - y a) / 2 by linarith),
      max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right hx, max_eq_right hy, max_eq_right (show e ≤ e + (b - x a) / 2 by linarith),
      max_eq_right (show e + (b - y a) / 2 ≤ e + (b - x a) / 2 + (b - y a) / 2 by linarith),
      max_eq_right (by linarith)]
    linarith

def cutoff (a : ℝ) : ℝ :=
  min (1246875 / 10000000 + a / 2) (99925 / 100000 / 3)

theorem scales (a : ℝ) :
    x a + y a = 49975 / 100000 ∧
    250125 / 1000000 + x a + y a = 1 / 2 + height ∧
    mass = height - 1 / 8000 ∧
    mass + x a / 2 = 1246875 / 10000000 + a / 2 ∧
    (2 * mass + x a + y a) / 3 = 99925 / 100000 / 3 := by
  unfold x y mass height
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Exact criterion for the square-root numerator, including necessity
from the second and fourth terms, even if X is slightly larger than Y. -/
theorem sqrt_cutoff {a : ℝ} (ha : a ≤ 55 / 100) (b : ℝ) :
    four a b (b / 2 - mass) < 0 ↔ b < cutoff a := by
  unfold four x y mass cutoff
  simp only [max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, h₂⟩, _, h₄⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Use the period estimate up to g = P^(1/10), then the two
terms of the Fourier estimate. All exponents are relative to cᵣ H. -/
def cost (a b : ℝ) : ℝ :=
  if b ≤ 1 / 10 then four a b (1 / 8 + b - mass)
  else max (four a b (b / 2 - mass)) (four a b (height - b / 2 - mass))

theorem period_bound {a b : ℝ} (hl : 3754 / 10000 ≤ a) (hu : a ≤ 55 / 100)
    (hb : b ≤ 1 / 10) :
    four a b (1 / 8 + b - mass) ≤ -(2475 / 100000) := by
  unfold four x y mass
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith

theorem reciprocal_bound {a b : ℝ} (hl : 3754 / 10000 ≤ a) (hu : a ≤ 55 / 100)
    (hb : 1 / 10 ≤ b) (hb' : b ≤ height) :
    four a b (height - b / 2 - mass) ≤ -(49875 / 1000000) := by
  unfold height at hb'
  unfold four x y mass height
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith

theorem reciprocal_absorbed {b : ℝ} (hb : height ≤ b) (a : ℝ) :
    four a b (height - b / 2 - mass) ≤ four a b (b / 2 - mass) := by
  rw [expansion, expansion]
  linarith

theorem cutoff_min {a : ℝ} (hl : 3754 / 10000 ≤ a) :
    3123875 / 10000000 ≤ cutoff a := by
  unfold cutoff
  exact le_min (by linarith) (by linarith)

/-- In particular any fixed distance below the cutoff gives a fixed
saving. Once the distance exceeds 0.02475 the period bound can be binding. -/
theorem saving {a b δ : ℝ} (hl : 3754 / 10000 ≤ a) (hu : a ≤ 55 / 100)
    (hp : 0 < δ) (hd : δ ≤ 2475 / 100000) (hb : b ≤ cutoff a - δ) :
    cost a b ≤ -δ := by
  unfold cost
  split
  · rename_i h
    exact (period_bound hl hu h).trans (neg_le_neg hd)
  · rename_i h
    have hs : four a b (b / 2 - mass) ≤ -δ := by
      have hcut := le_sub_iff_add_le.mp hb
      unfold cutoff at hcut
      obtain ⟨h₁, h₂⟩ := le_min_iff.mp hcut
      unfold four x y mass
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
    apply max_le hs
    rcases le_total b height with hb' | hb'
    · exact (reciprocal_bound hl hu (le_of_not_ge h) hb').trans (by linarith)
    · exact (reciprocal_absorbed hb' a).trans hs

/-- Both rational margins are sharp for this majorant. At the balanced
endpoint the last of the four terms sets the precise exponent. -/
theorem concrete :
    (∀ a b : ℝ, 3754 / 10000 ≤ a → a ≤ 55 / 100 → b ≤ 312 / 1000 →
      cost a b ≤ -(31 / 80000)) ∧
    cost (3754 / 10000) (312 / 1000) = -(31 / 80000) ∧
    (∀ b : ℝ, b ≤ 333 / 1000 → cost (1 / 2) b ≤ -(1 / 8000)) ∧
    cost (1 / 2) (333 / 1000) = -(1 / 8000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hl hu hb
    exact saving hl hu (by linarith) (by linarith) (by linarith [cutoff_min hl])
  · norm_num [cost, four, x, y, height, mass, max_def]
  · intro b hb
    unfold cost
    split
    · rename_i h
      exact (period_bound (by norm_num) (by norm_num) h).trans (by norm_num)
    · unfold four x y height mass
      rename_i h
      repeat' apply max_le
      all_goals linarith
  · norm_num [cost, four, x, y, height, mass, max_def]

/-- Exact for the displayed majorant. A different character-sum bound
could of course have a different range. -/
theorem cost_negative_iff {a : ℝ} (hl : 3754 / 10000 ≤ a) (hu : a ≤ 55 / 100)
    (b : ℝ) : cost a b < 0 ↔ b < cutoff a := by
  constructor
  · intro h
    unfold cost at h
    split at h
    · linarith [cutoff_min hl]
    · exact (sqrt_cutoff hu b).mp (max_lt_iff.mp h).1
  · intro he
    let δ := min (2475 / 100000) (cutoff a - b)
    have hp : 0 < δ := lt_min (by linarith) (by linarith)
    have hd : δ ≤ 2475 / 100000 := min_le_left _ _
    have hb : b ≤ cutoff a - δ := by
      have hδ : δ ≤ cutoff a - b := min_le_right _ _
      linarith
    exact lt_of_le_of_lt (saving hl hu hp hd hb) (neg_lt_zero.mpr hp)

end
end GrossCrossings.Directional.StripConductor
