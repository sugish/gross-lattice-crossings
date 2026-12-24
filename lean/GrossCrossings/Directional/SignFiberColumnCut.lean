import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single column in the cut bound for high moments

Here z denotes the base-two logarithm of the current prime, Δ a lower
bound on n − z, and ℓ the number of unmarked levels. The quantity below
is the base-two logarithm of the multiplier before charging any cost for
the probability of the column. Division by zero in ℝ gives the stipulated
value g(0) = 0 also when both j and u vanish.
-/

namespace GrossCrossings.Directional.SignFiberColumnCut

noncomputable section

def logWeight (j u z γ : ℝ) : ℝ := -j + z * (1 - γ * (u / (j + u)))

variable {n j u ℓ z γ Δ η : ℝ}

theorem zero_weight (z γ : ℝ) : logWeight 0 0 z γ = z := by
  simp [logWeight]

/-- Equation (7) on the nondegenerate branch. -/
theorem decompose (z γ : ℝ) (hn : n = j + u + ℓ) (hd : 0 < j + u) :
    logWeight j u z γ =
      -j * (1 - z / (n - ℓ)) - (γ - 1) * u * z / (n - ℓ) := by
  rw [hn, add_sub_cancel_right, logWeight]
  field_simp
  ring

private theorem scaled (z γ : ℝ) (hn : n = j + u + ℓ) (hd : 0 < j + u) :
    logWeight j u z γ * (j + u) =
      -j * (n - ℓ - z) - (γ - 1) * u * z := by
  rw [hn, logWeight]
  field_simp
  ring

private theorem degenerate (hj : 0 ≤ j) (hu : 0 ≤ u) (hd : 0 = j + u) :
    j = 0 ∧ u = 0 := by
  constructor <;> linarith

/-- All short unmarked prefixes can be pooled before taking expectation. -/
theorem small (hj : 0 ≤ j) (hu : 0 ≤ u) (hz : 0 ≤ z) (hγ : 1 ≤ γ)
    (hn : n = j + u + ℓ) (hΔ : Δ ≤ n - z) (hl : ℓ ≤ Δ) :
    logWeight j u z γ ≤ 0 := by
  rcases (add_nonneg hj hu).eq_or_lt with hd|hd
  · obtain ⟨rfl,rfl⟩ := degenerate hj hu hd
    rw [zero_weight]
    linarith
  · apply (mul_le_mul_iff_left₀ hd).mp
    rw [scaled z γ hn hd, zero_mul]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hj)
      (by linarith : 0 ≤ n - ℓ - z)).trans
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hu) hz))

/-- The probability charge costs ℓ in the base-two logarithm. This form of
(8) holds for every ℓ, including the last level when j = u = 0. -/
theorem charged (hj : 0 ≤ j) (hu : 0 ≤ u) (hz : 0 ≤ z) (hγ : 1 ≤ γ)
    (hn : n = j + u + ℓ) (hΔ : Δ ≤ n - z) :
    logWeight j u z γ - ℓ ≤ -min ℓ Δ := by
  rcases (add_nonneg hj hu).eq_or_lt with hd|hd
  · obtain ⟨rfl,rfl⟩ := degenerate hj hu hd
    rw [zero_weight]
    linarith [min_le_right ℓ Δ]
  · have h₁ := mul_le_mul_of_nonneg_right (min_le_left ℓ Δ) hu
    have h₂ := mul_le_mul_of_nonneg_right ((min_le_right ℓ Δ).trans hΔ) hj
    have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hu) hz
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [scaled z γ hn hd, h₁, h₂, h₃]

theorem large (hj : 0 ≤ j) (hu : 0 ≤ u) (hz : 0 ≤ z) (hγ : 1 ≤ γ)
    (hn : n = j + u + ℓ) (hΔ : Δ ≤ n - z) (hD : 0 ≤ Δ) (hl : Δ/2 ≤ ℓ) :
    logWeight j u z γ - ℓ ≤ -(Δ/2) :=
  (charged hj hu hz hγ hn hΔ).trans (neg_le_neg (le_min hl (by linarith)))

/-- On small prefixes the first term in (7) alone suffices when j dominates. -/
theorem small_j (hj : 0 ≤ j) (hu : 0 ≤ u) (hz : 0 ≤ z) (hγ : 1 ≤ γ)
    (hn : n = j + u + ℓ) (hΔ : Δ ≤ n - z) (hD : 0 ≤ Δ)
    (hl : ℓ ≤ Δ/2) (hcase : (n-ℓ)/2 ≤ j) :
    logWeight j u z γ ≤ -(Δ/4) := by
  rcases (add_nonneg hj hu).eq_or_lt with hd|hd
  · have h := small hj hu hz hγ hn hΔ (by linarith)
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right (show (j+u)/2 ≤ j by linarith)
      (show 0 ≤ Δ/2 by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (show Δ/2 ≤ n-ℓ-z by linarith) hj
    have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hu) hz
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [scaled z γ hn hd, h₁, h₂, h₃]

/-- Otherwise the second term in (7) controls the loss. -/
theorem small_u (hj : 0 ≤ j) (hz : 0 ≤ z) (hγ : 1 ≤ γ)
    (hn : n = j + u + ℓ) (hΔ : Δ ≤ n - z) (hD : 0 ≤ Δ)
    (hl : ℓ ≤ Δ/2) (hcase : j < (n-ℓ)/2) :
    logWeight j u z γ ≤ -((γ-1)*z/2) := by
  have hd : 0 < j + u := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (show (j+u)/2 ≤ u by linarith)
    (mul_nonneg (sub_nonneg.mpr hγ) hz)
  have h₂ := mul_nonneg hj (show 0 ≤ n-ℓ-z by linarith)
  apply (mul_le_mul_iff_left₀ hd).mp
  linarith only [scaled z γ hn hd, h₁, h₂]

/-- For the stronger frequency exponent γ = 1 + η/2, only the long
prefixes are charged individually. This bound is independent of the split. -/
theorem gain (hj : 0 ≤ j) (hu : 0 ≤ u) (hz : 0 ≤ z) (hη : 0 ≤ η)
    (hn : n = j + u + ℓ) (hΔ : Δ ≤ n - z) (hD : 0 ≤ Δ) :
    (if ℓ ≤ Δ/2 then logWeight j u z (1 + η/2)
      else logWeight j u z (1 + η/2) - ℓ) ≤ -min (Δ/4) (η/4*z) := by
  have hγ : 1 ≤ 1 + η/2 := by linarith
  split
  · rename_i hl
    rcases le_or_gt ((n-ℓ)/2) j with hcase|hcase
    · exact (small_j hj hu hz hγ hn hΔ hD hl hcase).trans (neg_le_neg (min_le_left _ _))
    · have h := small_u hj hz hγ hn hΔ hD hl hcase
      exact h.trans (neg_le_neg ((min_le_right _ _).trans_eq (by ring)))
  · rename_i hl
    exact (large hj hu hz hγ hn hΔ hD (le_of_not_ge hl)).trans
      (neg_le_neg ((min_le_left _ _).trans (by linarith)))

end
end GrossCrossings.Directional.SignFiberColumnCut
