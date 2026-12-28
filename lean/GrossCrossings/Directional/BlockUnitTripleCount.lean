import GrossCrossings.Directional.BlockUnitTripleSieve

/-!
# Explicit discrepancy in the truncated primitive block count

The error sum has no dependence on the location of the intervals.
The cutoff M only needs to dominate the absolute values of their
odd third coordinates.
-/

namespace GrossCrossings.Directional.BlockUnit

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

variable {l r s t v w : ℝ} {M : ℕ}

def oddDensity (M : ℕ) : ℝ :=
  (∑ d ∈ oddCutoff M, (μ d:ℝ) / (d:ℝ)^3) / 8

theorem primitiveCount_error (hl : l ≤ r) (hs : s ≤ t) (hv : v ≤ w)
    (hM : ∀ u ∈ progression v w 2 1, u.natAbs ≤ M) :
    |primitiveCount l r s t v w - (r-l)*(t-s)*(w-v)*oddDensity M| ≤
      ∑ d ∈ oddCutoff M, tripleError (r-l) (t-s) (w-v) d := by
  unfold oddDensity
  rw [primitiveCount_eq l r s t hM, ← mul_div_assoc,
    mul_comm _ (∑ d ∈ oddCutoff M, (μ d:ℝ)/(d:ℝ)^3), mul_div_assoc, sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  have h := tripleCount_error hl hs hv (mem_filter.mp hd).2
  have hm : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [show (μ d:ℝ) / (d:ℝ)^3 * ((r-l)*(t-s)*(w-v)/8) =
      (μ d:ℝ)*((r-l)*(t-s)*(w-v)/(8*(d:ℝ)^3)) by ring, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (by rwa [one_mul])

end
end GrossCrossings.Directional.BlockUnit
