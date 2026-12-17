import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponent margins in the fixed-character family bound

Lower-case variables u,f,m,g denote the exponents of U,f,m,g.
All exponent inequalities precede subpower losses. Constants in
U ≍ P^u are harmless, including the factor √2 at the upper endpoint.
This certificate checks the numerical implications of the analytic
estimates, not the character bounds or the lattice counts themselves.
-/

namespace GrossCrossings.Directional.HighCRT
noncomputable section

def H : ℝ := 249875 / 1000000
def X (u : ℝ) : ℝ := u - 250125 / 1000000
def Y (u : ℝ) : ℝ := 749875 / 1000000 - u
def M (f : ℝ) : ℝ := 2 * H - f
def B (m : ℝ) : ℝ := m / 8
def A (m : ℝ) : ℝ := m / 2 - 8 / 1000 - B m

/-- The first two terms appear both in the small-modulus estimate
and after summing the gcd loss over plane sums in the large case. -/
def smallMoment (u f g : ℝ) : ℝ :=
  max (g - 2 * H) (f - H - X u)

/-- Logarithmic exponent of the right side of (7). -/
def complete (m : ℝ) : ℝ :=
  B m + max (2 * m + 8 * B m) (m + 16 * B m)

/-- The two collision moments both cost AM. The Hölder powers are
14 and 1 before dividing by (ABM)^16. -/
def sixteenth (f m : ℝ) : ℝ :=
  15 * (A m + M f) + complete m - 16 * (A m + B m + M f)

/-- Aggregate exponents after removing the short directions and
large divisors, followed by the gcd loss in section 2. -/
def plane (f m : ℝ) : ℝ :=
  max (max (-(2 / 1000)) (f / 2 - H)) (sixteenth f m / 16)

def largeMoment (u f m : ℝ) : ℝ :=
  max (plane f m) (max (-X u) (f - H - X u))

structure LargeChecks (f m : ℝ) : Prop where
  lower : 124525 / 1000000 < m
  complement : 1 / 2 - f - m < 1 / 1000
  divisor : 2 / 1000 + (1 / 2 - f - m) < 3 / 1000
  sizes : 38696875 / 1000000000 < A m ∧ 15565625 / 1000000000 < B m ∧
    125275 / 1000000 ≤ M f
  translation : 3 / 1000 + (f / 2 + 1 / 1000) + A m + B m - H ≤ -(3875 / 1000000)
  no_wrap : H + A m - (m + (f / 2 - 1 / 1000)) < -(22190625 / 1000000000)
  ratios : A m - M f < -(85578125 / 1000000000) ∧
    H - (f / 2 - 1 / 1000) - M f ≤ -(616375 / 10000000)
  moment : complete m = B m + 3 * m ∧
    sixteenth f m = m + B m - A m - M f ∧
    sixteenth f m ≤ 825 / 100000 - m / 4
  strict : sixteenth f m < -(2288125 / 100000000) ∧ sixteenth f m < -(22 / 1000)
  summed : plane f m ≤ -(1 / 1000)

theorem large_checks {f m : ℝ} (hf : f ≤ 374475 / 1000000)
    (hl : 499 / 1000 < f + m) (hu : f + m ≤ 1 / 2) : LargeChecks f m := by
  have hc : complete m = B m + 3 * m := by
    unfold complete B
    rw [max_eq_left (by linarith)]
    linarith
  have hs : sixteenth f m = m + B m - A m - M f := by
    unfold sixteenth
    rw [hc]
    unfold B
    linarith
  have ht : sixteenth f m ≤ 825 / 100000 - m / 4 := by
    rw [hs]
    unfold A B M H
    linarith
  have he : sixteenth f m < -(2288125 / 100000000) := by linarith
  constructor
  · linarith
  · linarith
  · linarith
  · unfold A B M H
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · unfold A B H
    linarith
  · unfold H A B
    linarith
  · unfold A B M H
    constructor <;> linarith
  · exact ⟨hc, hs, ht⟩
  · exact ⟨he, by linarith⟩
  · unfold plane H
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)

theorem both_ranges {u f m g : ℝ} (hl : 3754 / 10000 ≤ u) (hu : u ≤ 1 / 2)
    (hf : f ≤ Y u) (hm : f + m ≤ 1 / 2) (hg : g ≤ f + m) :
    X u + Y u = 2 * H ∧ 125275 / 1000000 ≤ X u ∧ H ≤ Y u ∧
    Y u ≤ 374475 / 1000000 ∧ f < u ∧
    (f + m ≤ 499 / 1000 →
      g - 2 * H ≤ -(75 / 100000) ∧ smallMoment u f g ≤ -(675 / 1000000)) ∧
    (499 / 1000 < f + m →
      LargeChecks f m ∧ largeMoment u f m ≤ -(675 / 1000000)) := by
  unfold Y at hf
  have hfx : f - H - X u ≤ -(675 / 1000000) := by unfold H X; linarith
  refine ⟨?_, by unfold X; linarith, by unfold H Y; linarith,
    by unfold Y; linarith, by linarith, ?_, ?_⟩
  · unfold X Y H
    linarith
  · intro h
    have hw : g - 2 * H ≤ -(75 / 100000) := by unfold H; linarith
    exact ⟨hw, max_le (by linarith) hfx⟩
  · intro h
    have hc := large_checks (by linarith : f ≤ 374475 / 1000000) h hm
    have hs := hc.summed
    exact ⟨hc, max_le (by linarith) (max_le (by unfold X; linarith) hfx)⟩

/-- Cauchy, restoration of the row normalization, and the union over
at most P^0.0001 families. -/
theorem normalized {e : ℝ} (he : e ≤ -(675 / 1000000)) :
    e / 2 + 1 / 8000 ≤ -(2125 / 10000000) ∧
    e / 2 + 1 / 8000 < -(2 / 10000) ∧
    e / 2 + 1 / 8000 + 1 / 10000 ≤ -(1125 / 10000000) ∧
    e / 2 + 1 / 8000 + 1 / 10000 < -(1 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end
end GrossCrossings.Directional.HighCRT
