import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed lower bounds and the test with a corrected lowest cell

Finite checks for cross-right.md and cross-right-ties.md. The sieve,
the limiting argument for the mesh, and the signed errors are inputs.
-/

namespace GrossCrossings.Directional.CrossBudget
noncomputable section

def α : ℝ := 376 / 1000
def θ : ℝ := 3759 / 10000
def a : ℝ := 188 / 1000
def b : ℝ := 1 / 5
def c : ℝ := 1 / 4
def d : ℝ := (1 - θ) / 3
def z : ℝ := (1 - 2 * d) / 3

def ratio (u v : ℝ) : ℝ := v * (α - u) / (u * (α - v))
def band (u v : ℝ) : ℝ := 2 / α * Real.log (ratio u v)

/-- The three real logarithms are bounded by explicit finite lower
sums for the exponential function. -/
theorem log_bounds :
    Real.log (ratio a z) ≤ 7071504 / 100000000 ∧
    Real.log (ratio z b) ≤ 5711834 / 100000000 ∧
    Real.log (ratio d c) ≤ 47124624 / 100000000 := by
  refine ⟨?_, ?_, ?_⟩
  · apply (Real.log_le_iff_le_exp (by norm_num [ratio, θ, α, d, a, z])).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [ratio, θ, α, d, a, z, Finset.sum_range_succ, Nat.factorial]
  · apply (Real.log_le_iff_le_exp (by norm_num [ratio, θ, α, d, z, b])).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [ratio, θ, α, d, z, b, Finset.sum_range_succ, Nat.factorial]
  · apply (Real.log_le_iff_le_exp (by norm_num [ratio, θ, α, d, c])).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [ratio, θ, α, d, c, Finset.sum_range_succ, Nat.factorial]

def cost : ℝ := 2 / a + 5 / 9 * band a z + 2 / 3 * band z b + 1 / 3 * band d c

theorem selberg_cost : cost < 1188536 / 100000 := by
  obtain ⟨h₁, h₂, h₃⟩ := log_bounds
  unfold cost band α
  change 2 / (188 / 1000 : ℝ) + _ + _ + _ < _
  linarith only [h₁, h₂, h₃]

/-- The perturbation of the limiting cost and the two vanishing errors
share a total allowance of one part in 100000. -/
theorem original {A B C F I : ℝ} (hb : 0 < B) (ha : 0 ≤ A)
    (hc : C ≤ (cost + 1 / 200000) * B) (hi : 0.07432 ≤ 2 * I)
    (herr : F ≥ A - C - (1 - 2 * I) * B - (1 / 20000 + 1 / 200000) * B) :
    -12.8111 * B ≤ F := by
  have hcost := mul_le_mul_of_nonneg_right selberg_cost.le hb.le
  have hcredit := mul_le_mul_of_nonneg_right hi hb.le
  linarith only [hb, ha, hc, herr, hcost, hcredit]

/-- Here C counts only the triple cost and F is the corrected sum. -/
theorem corrected {A B C F I : ℝ} (hb : 0 < B) (ha : 0 ≤ A)
    (hc : C ≤ (2 / a + 1 / 200000) * B) (hi : 0.07432 ≤ 2 * I)
    (herr : F ≥ A - C - (1 - 2 * I) * B - (1 / 20000 + 1 / 200000) * B) :
    -11.5641 * B ≤ F := by
  unfold a at hc
  have hcredit := mul_le_mul_of_nonneg_right hi hb.le
  linarith only [hb, ha, hc, herr, hcredit]

/-- A two-sided comparison with D = prime mass minus the relevant cost. -/
theorem threshold {D B F I : ℝ} (hb : 0 < B)
    (hl : 0.07432 ≤ 2 * I) (hu : 2 * I ≤ 0.07437)
    (he : |F - (D - (1 - 2 * I) * B)| ≤ (1 / 20000 + 1 / 200000) * B) :
    (0.00074 * B ≤ D → -0.925 * B ≤ F) ∧
    (-0.925 * B ≤ F → 0.00057 * B ≤ D) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor
  · intro h
    linarith only [hb, h₁, h, mul_le_mul_of_nonneg_right hl hb.le]
  · intro h
    linarith only [hb, h₂, h, mul_le_mul_of_nonneg_right hu hb.le]

end
end GrossCrossings.Directional.CrossBudget
