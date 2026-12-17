import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A positive moment test without the prime column

S consists of the retained cofactors other than one. In the
application it is the set of odd integers in [3, Y]. H is the
harmonic sum including one. The analytic estimate for the total
mass and the proposed upper bound for the second moment are
hypotheses in the last theorem.
-/

namespace GrossCrossings.Directional.CrossCMPrime

noncomputable section

def harmonic (S : Finset ℕ) : ℝ := 1 + ∑ v ∈ S, 1 / (v : ℝ)

def moment (S : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ v ∈ S, (v : ℝ) * d v ^ 2

def variance (S : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ v ∈ S, (v : ℝ) * (d v - 2 / (v : ℝ)) ^ 2

def total (S : Finset ℕ) (d : ℕ → ℝ) : ℝ := d 1 + ∑ v ∈ S, d v

/-- Completion of the square, keeping the endpoint error. -/
theorem moment_identity {S : Finset ℕ} (hs : ∀ v ∈ S, 1 < v) (d : ℕ → ℝ) :
    moment S d = 4 * harmonic S + 4 - 4 * d 1 + variance S d +
      4 * (total S d - 2 * harmonic S) := by
  have hpoint (v : ℕ) (hv : v ∈ S) :
      (v : ℝ) * d v ^ 2 =
        (v : ℝ) * (d v - 2 / (v : ℝ)) ^ 2 +
          4 * d v - 4 * (1 / (v : ℝ)) := by
    have hv₀ : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs v hv; omega)
    field_simp
    ring
  unfold moment
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold harmonic variance total
  ring

theorem variance_nonneg (S : Finset ℕ) (d : ℕ → ℝ) : 0 ≤ variance S d :=
  Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg v) (sq_nonneg _)

/-- If the first moment is short by at most ε, the lower bound
for the prime column loses at most ε. -/
theorem prime_lower {S : Finset ℕ} (hs : ∀ v ∈ S, 1 < v) (d : ℕ → ℝ)
    {η ε : ℝ} (hfirst : 2 * harmonic S - ε ≤ total S d)
    (hsecond : moment S d ≤ 4 * harmonic S + 4 - η) :
    η / 4 - ε ≤ d 1 := by
  linarith [moment_identity hs d, variance_nonneg S d]

end

end GrossCrossings.Directional.CrossCMPrime
