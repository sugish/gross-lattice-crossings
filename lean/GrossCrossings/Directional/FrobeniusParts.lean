import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The three contributions to the logarithm of a gcd

Definitions for Section 5 of `paper/directional/pairs/frobenius-tail.md`.
The threshold itself is included only in the first part.
-/

namespace GrossCrossings.Directional.FrobeniusParts

/-- First occurrences at or below the logarithmic threshold. -/
noncomputable def X1 (q : ℕ) (A : ℝ) (t : ℕ) : ℝ :=
  ∑ p ∈ q.primeFactors, if p ∣ t ∧ Real.log p ≤ A then Real.log p else 0

/-- All occurrences after the first, with truncated subtraction in ℕ. -/
noncomputable def X2 (q t : ℕ) : ℝ :=
  ∑ p ∈ q.primeFactors, (((Nat.gcd q t).factorization p - 1 : ℕ) : ℝ) * Real.log p

/-- First occurrences strictly above the logarithmic threshold. -/
noncomputable def X3 (q : ℕ) (A : ℝ) (t : ℕ) : ℝ :=
  ∑ p ∈ q.primeFactors, if p ∣ t ∧ A < Real.log p then Real.log p else 0

end GrossCrossings.Directional.FrobeniusParts
