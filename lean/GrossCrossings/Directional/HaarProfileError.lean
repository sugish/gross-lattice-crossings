import GrossCrossings.Directional.HaarLogError
import GrossCrossings.Directional.HaarCorrError
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Quadratic remainder of the normalized Haar profile -/

namespace GrossCrossings.Directional.HaarProfileError
open Filter Asymptotics WindowDensity
open scoped Topology

/-- The error in the product splits into two bounded multiples of the
individual errors and the product of the two linear terms. -/
theorem product_error {A B : ℝ → ℝ} {a b : ℝ}
    (hA : Tendsto A (𝓝[>] 0) (𝓝 1))
    (ha : (fun z => A z - (1 + z * a)) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2))
    (hb : (fun z => B z - (1 + z * b)) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2)) :
    (fun z => A z * B z - (1 + z * (b + a))) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hB : Tendsto (fun z : ℝ => 1 + z * b) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hz.mul_const b).const_add 1
  have h₁ := (hA.isBigO_one ℝ).mul hb
  have h₂ := ha.mul (hB.isBigO_one ℝ)
  simp only [one_mul] at h₁
  simp only [mul_one] at h₂
  have h₃ := isBigO_const_mul_self (a*b) (fun z : ℝ => z^2) (𝓝[>] 0)
  apply ((h₁.add h₂).add h₃).congr_left
  intro z
  ring

theorem profile_error_of {n : ℕ} (C : ℝ)
    (hpow : (fun z : ℝ => (Real.log (1 + z) / z) ^ exponent n -
      (1 + z * (-exponent n / 2))) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2))
    (hcorr : (fun z : ℝ => correction (weighted (flat n)) (Real.log (1 + z)) -
      (1 + z * firstCorrection n)) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2)) :
    (fun z : ℝ => profile (weighted (flat n)) C z / z ^ exponent n -
      C * (1 + z * firstZ n)) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  have hp : Tendsto (fun z : ℝ => (Real.log (1 + z) / z) ^ exponent n)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using log_ratio.rpow_const (p := exponent n) (.inl one_ne_zero)
  have h := (product_error hp hpow hcorr).const_mul_left C
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  have hs := Real.log_pos (show 1 < 1 + z by linarith)
  rw [profile, Real.div_rpow hs.le hz.le, ← firstZ_eq]
  ring

/-- The normalized edge profile has a quadratic remainder at every fixed
positive dimension, with arbitrary real prefactor C. -/
theorem profile_error {n : ℕ} (hn : 1 ≤ n) (C : ℝ) :
    (fun z : ℝ => profile (weighted (flat n)) C z / z ^ exponent n -
      C * (1 + z * firstZ n)) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) :=
  profile_error_of C (HaarLogError.power _) (HaarCorrError.correction_error hn)

end GrossCrossings.Directional.HaarProfileError
