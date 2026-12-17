import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fixed least-prime rectangles

The face count starts from the number of possible distinct partners
and the constraint on the second deletion if every partner is used.
The logarithm majorant, simplex moment formulas, sieve bounds and
asymptotic estimates in high-lower.md are paper inputs.
-/

namespace GrossCrossings.Directional.HighLower

/-- The two multiplicity cases in the checker, in units of one ninth.
Here k is the number of factors, d the number of distinct factors, e
the size of the nearby initial set, and D the number of actual losses.
If all factors are distinct and all partners are used, deleting the
least two leaves a third nearby prime. -/
theorem face_credit {k d e D : ℕ} (hk : k = 4 ∨ k = 5) (hd : d ≤ k)
    (hD : D < d) (hclose : d = k → D + 1 = d → 3 ≤ e) :
    9 * D ≤ 18 + (if k = 4 then 3 * e else 3 * d + e) := by
  rcases hk with hk | hk
  · rw [if_pos hk]
    by_cases heq : d = k ∧ D + 1 = d
    · have h := hclose heq.1 heq.2
      omega
    · omega
  · rw [if_neg (show k ≠ 4 by omega)]
    by_cases heq : d = k ∧ D + 1 = d
    · have h := hclose heq.1 heq.2
      omega
    · omega

/-- The counts lo and hi refer to distinct factors in the lower and
upper bands, respectively. The triple costs at
most two and cannot occur with a loss on the four- or five-factor face. -/
theorem combined_credit {k d e D T lo hi : ℕ}
    (hT : T ≤ 2) (hdisjoint : D ≠ 0 → T = 0)
    (hface : D ≠ 0 → (k = 4 ∨ k = 5) ∧ d ≤ k ∧ D < d ∧
      (d = k → D + 1 = d → 3 ≤ e))
    (hfour : k = 4 → e ≤ lo + hi)
    (hfive : k = 5 → d ≤ lo + hi ∧ e ≤ lo) :
    9 * (T + D) ≤ 18 + 4 * lo + 3 * hi := by
  by_cases h : D = 0
  · omega
  obtain ⟨hk, hd, hD, hclose⟩ := hface h
  have hzero := hdisjoint h
  have hc := face_credit hk hd hD hclose
  rcases hk with hk | hk
  · rw [if_pos hk] at hc
    have he := hfour hk
    omega
  · rw [if_neg (show k ≠ 4 by omega)] at hc
    obtain ⟨hd', he⟩ := hfive hk
    omega

/-- Rational majorant for the series of 2 atanh z when 0 ≤ z < 1. -/
def logMajor (x : ℚ) : ℚ :=
  let z := (x - 1) / (x + 1)
  2 * (z + z^3 / 3 + z^5 / 5 + z^7 / 7 + z^9 / (9 * (1 - z^2)))

def band (u v : ℚ) : ℚ :=
  let θ : ℚ := 3759 / 10000
  2 / θ * logMajor (v * (θ - u) / (u * (θ - v)))

theorem selberg_cost :
    let a : ℚ := 18795 / 100000
    let b : ℚ := 20001 / 100000
    let c : ℚ := 25001 / 100000
    2 / a + 4 / 9 * band a b + 1 / 3 * band b c < 11934 / 1000 := by
  norm_num [band, logMajor]

/-- Jensen lower and secant upper expressions for 2I. -/
theorem triple_constants :
    let θ : ℚ := 3759 / 10000
    let h := 3 * θ - 1
    let m := θ^3 - h * θ^2 + h^2 * θ / 4 - h^3 / 60
    h^2 / (6 * m) = 40768225000 / 548529469063 ∧
    7432 / 100000 < h^2 / (6 * m) ∧
    h^2 / 6 * (27 + (1 - 27 * m) / ((1 - 2 * θ) * θ^2)) < 7437 / 100000 := by
  norm_num

/-- The combined comparison uses absolute errors at most 1/20000 of
the comparison prime mass plus 1/200000 for the vanishing errors. -/
theorem transfer {A B C F I : ℝ} (hb : 0 < B)
    (hl : 7432 / 100000 ≤ 2 * I) (hu : 2 * I ≤ 7437 / 100000)
    (herr : |F - (A - C - (1 - 2 * I) * B)| ≤ (1 / 20000 + 1 / 200000) * B) :
    (0 ≤ A → C ≤ 11934 / 1000 * B → -(1287 / 100) * B ≤ F) ∧
    (-(925 / 1000) * B ≤ F → 57 / 100000 * B ≤ A - C) ∧
    (74 / 100000 * B ≤ A - C → -(925 / 1000) * B ≤ F) := by
  have h1 := mul_le_mul_of_nonneg_right hl hb.le
  have h2 := mul_le_mul_of_nonneg_right hu hb.le
  obtain ⟨h3, h4⟩ := abs_le.mp herr
  refine ⟨?_, ?_, ?_⟩
  · intro ha hc
    linarith only [hb, ha, hc, h1, h3]
  · intro hf
    linarith only [hb, h2, h4, hf]
  · intro ha
    linarith only [hb, h1, h3, ha]

end GrossCrossings.Directional.HighLower
