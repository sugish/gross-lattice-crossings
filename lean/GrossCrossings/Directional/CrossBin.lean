import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GrossCrossings.Directional.CrossBin

open Finset

/-- Return to a subpopulation from an upper bound with a common main
term M. Only the first moment is multiplied by the rounding loss. -/
theorem return_square {ι : Type*} (I : Finset ι) (x e : ι → ℝ) (M : ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hmaj : ∀ i ∈ I, x i ≤ M + e i) :
    ∑ i ∈ I, (x i)^2 ≤ 2 * M * ∑ i ∈ I, x i + ∑ i ∈ I, (e i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (hmaj i hi) (hx i hi), sq_nonneg (x i - e i)]

/-- The main exponents, with the small Fourier truncation losses
omitted. The analytic estimates that lead to them are paper inputs. -/
theorem jacobi_scales :
    (0.49975 : ℝ) / 2 + 3 / 16 = 0.437375 ∧
    -0.50025 + 0.250125 + 1.0005 - (0.015 : ℝ) = 0.735375 ∧
    -0.5 + 0.250125 - 0.4995 + (0.735375 : ℝ) = -0.014 ∧
    2 * (2 * (0.06 : ℝ) + 0.001) + 0.249875 - 2 * 0.24975 = -0.007625 ∧
    (0.249875 : ℝ) - 0.24975 = 0.000125 := by
  norm_num

/-- Including the outer number of logarithmic bins, for a common
centre and a freely chosen centre per first entry respectively. -/
theorem ratio_scales :
    (0.029 : ℝ) - 0.0292 + 0.000125 = -0.000075 ∧
    (0.029 : ℝ) + (0.000125 - 0.0582) / 2 = -0.0000375 := by
  norm_num

end GrossCrossings.Directional.CrossBin
