import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponents for the multiplicative-energy bound

Here m, E, y are the exponents of the cardinality, the energy and
the shell length. The analytic moment bounds and the Schur test
are external inputs. All comparisons precede subpower factors.
-/

namespace GrossCrossings.Directional.HighEnergy
noncomputable section

/-- The two uses of (3), including the shell multiplicity 1/Y
after removing H. The tenth moment costs (q + Y^5) Y^5. -/
theorem shell (m E y : ℝ) :
    let second := 6 * m / 5 + E / 5 + (max (1 / 2) (5 * y) + 5 * y) / 5
    (y ≤ 1 / 10 → m + second - y = 11 * m / 5 + E / 5 + 1 / 10) ∧
    (1 / 10 ≤ y → (second + (1 / 2 + E)) / 2 - y = 3 * m / 5 + 3 * E / 5 + 1 / 4) := by
  dsimp
  constructor
  · intro h
    rw [max_eq_left (by linarith)]
    linarith
  · intro h
    rw [max_eq_right (by linarith)]
    linarith

theorem energy {a m E : ℝ} (ha : a ≤ 7375 / 100000) (hm : m ≤ 4 * a + 1 / 2000)
    (h : 249625 / 1000000 - 2 * a + E ≤
      max (11 * m / 5 + E / 5 + 1 / 10) (3 * m / 5 + 3 * E / 5 + 1 / 4)) :
    m ≤ 2955 / 10000 ∧
    (E ≤ (10 * a - 748125 / 1000000) / 4 + 11 * m / 4 ∨
      E ≤ (20 * a + 375 / 100000) / 4 + 3 * m / 2) ∧
    (10 * a - 748125 / 1000000) / 4 + 11 * m / 4 ≤ 80996875 / 100000000 ∧
    (20 * a + 375 / 100000) / 4 + 3 * m / 2 ≤ 8129375 / 10000000 ∧
    E ≤ 814 / 1000 := by
  rcases le_max_iff.mp h with h₁ | h₂
  · exact ⟨by linarith, .inl (by linarith), by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, .inr (by linarith), by linarith, by linarith, by linarith⟩

/-- Weight the square root of (4) using the input fourth moment. -/
theorem weighted {m E D : ℝ} (δ : ℝ) (h : m / 4 + D ≤ 1 / 8000) (he : E ≤ 814 / 1000) :
    D + (m / 2 + E / 8 + 1 / 16 - (1 / 2 - δ) / 2) / 2 ≤
      -(4275 / 100000) + δ / 4 := by
  linarith

theorem bands {δ τ : ℝ}
    (h : (δ ≤ 1246 / 10000 ∧ τ ≤ 225 / 10000) ∨ (δ ≤ 1241 / 10000 ∧ τ ≤ 23 / 1000))
    (hl : τ ≤ δ) :
    let cost := τ / 2 + max 0 (τ - δ) / 2;
    -(7375 / 100000) + δ / 2 + cost ≤ -(2 / 10000) ∧
    -(20675 / 1000000) + cost ≤ -(9175 / 1000000) ∧
    -(4275 / 100000) + δ / 4 + cost ≤ -(225 / 1000000) := by
  dsimp
  rw [max_eq_left (by linarith : τ - δ ≤ 0)]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem schur {δ τ m : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ τ) (ht : τ ≤ 23 / 1000)
    (hm : m ≤ 4 * (24 / 1000) + 1 / 2000) :
    -(24 / 1000) + δ / 2 + τ / 2 + (τ - δ) / 2 ≤ -(1 / 1000) ∧
    m ≤ 965 / 10000 ∧ 7 * m / 8 - 3 / 16 + δ / 2 < 0 ∧
    m + 3 * τ / 2 + 1 / 4 - (1 / 2 + δ) ≤ -(119 / 1000) ∧
    2 * τ - (1 / 2 + δ) < 0 ∧ -(20675 / 1000000) + τ / 2 ≤ -(9175 / 1000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem cross {δ τ : ℝ} (hd : δ ≤ 1246 / 10000) (ht : τ ≤ 23 / 1000) :
    49 / 1000 + 1 / 8000 - 18725 / 100000 + τ + δ / 2 ≤ -(52825 / 1000000) ∧
    (49 / 1000 : ℝ) + 1 / 8000 - 18725 / 100000 + 23 / 1000 + 623 / 10000 =
      -(52825 / 1000000) := by
  constructor <;> linarith

end
end GrossCrossings.Directional.HighEnergy
