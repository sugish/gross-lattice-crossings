import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Weighted and grouped second-moment tests

The first two theorems use the cofactor weight h with the prime
column kept separate and of weight one. For arbitrary groups the
weights w only have to be positive and sum to h₀ − 1. The analytic
first-moment estimate and the desired upper bound for the composite
columns are hypotheses. No assertion of prime production is made here.
-/

namespace GrossCrossings.Directional.CrossWeightedPrime

noncomputable section

def harmonic (S : Finset ℕ) (h : ℕ → ℝ) : ℝ :=
  1 + ∑ v ∈ S, h v / (v : ℝ)

def moment (S : Finset ℕ) (h d : ℕ → ℝ) : ℝ :=
  ∑ v ∈ S, (v : ℝ) * h v * d v ^ 2

def variance (S : Finset ℕ) (h d : ℕ → ℝ) : ℝ :=
  ∑ v ∈ S, (v : ℝ) * h v * (d v - 2 / (v : ℝ)) ^ 2

def total (S : Finset ℕ) (h d : ℕ → ℝ) : ℝ :=
  d 1 + ∑ v ∈ S, h v * d v

/-- Weighted completion of the square away from the prime column. -/
theorem moment_identity {S : Finset ℕ} (hs : ∀ v ∈ S, 1 < v) (h d : ℕ → ℝ) :
    moment S h d = 4 * harmonic S h + 4 - 4 * d 1 + variance S h d +
      4 * (total S h d - 2 * harmonic S h) := by
  have hp (v : ℕ) (hv : v ∈ S) :
      (v : ℝ) * h v * d v ^ 2 =
        (v : ℝ) * h v * (d v - 2 / (v : ℝ)) ^ 2 +
          4 * (h v * d v) - 4 * (h v / (v : ℝ)) := by
    have hn : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs v hv; omega)
    field_simp
    ring
  unfold moment
  rw [Finset.sum_congr rfl hp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold harmonic variance total
  ring

theorem weighted_lower {S : Finset ℕ} (hs : ∀ v ∈ S, 1 < v) (h d : ℕ → ℝ)
    (hh : ∀ v ∈ S, 0 ≤ h v) {η ε : ℝ}
    (hfirst : 2 * harmonic S h - ε ≤ total S h d)
    (hsecond : moment S h d ≤ 4 * harmonic S h + 4 - η) :
    η / 4 - ε ≤ d 1 := by
  have hv : 0 ≤ variance S h d :=
    Finset.sum_nonneg fun v hv =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg v) (hh v hv)) (sq_nonneg _)
  linarith [moment_identity hs h d]

variable {ι : Type*} {S : Finset ι} {x w : ι → ℝ}

/-- A free choice of the tangent parameter also gives the sharp
threshold when the prime column is absent. -/
theorem block_identity (hw : ∀ i ∈ S, 0 < w i) (x : ι → ℝ) (t : ℝ) :
    (∑ i ∈ S, x i ^ 2 / w i) =
      2 * t * (∑ i ∈ S, x i) - t ^ 2 * (∑ i ∈ S, w i) +
        ∑ i ∈ S, (x i - t * w i) ^ 2 / w i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn := (hw i hi).ne'
  field_simp
  ring

/-- Only the sum of the positive weights matters. The xᵢ may even be signed. -/
theorem grouped_lower {h₀ d η ε : ℝ}
    (hh : h₀ = 1 + ∑ i ∈ S, w i) (hw : ∀ i ∈ S, 0 < w i)
    (hd : 0 ≤ d) (hfirst : |d + (∑ i ∈ S, x i) - 2 * h₀| ≤ ε)
    (hsecond : (∑ i ∈ S, x i ^ 2 / w i) ≤ 4 * h₀ ^ 2 / (h₀ - 1) - η) :
    η * (h₀ - 1) / (4 * h₀) - ε ≤ d := by
  have hsum : (∑ i ∈ S, w i) = h₀ - 1 := by linarith
  have hnonneg : 0 ≤ h₀ - 1 := by
    rw [← hsum]
    exact Finset.sum_nonneg fun i hi => (hw i hi).le
  rcases hnonneg.eq_or_lt with hz | hp
  · rw [← hz, mul_zero, zero_div]
    linarith [(abs_nonneg _).trans hfirst]
  have h0 : 0 < h₀ := by linarith
  let t := 2 * h₀ / (h₀ - 1)
  have hv : 0 ≤ ∑ i ∈ S, (x i - t * w i) ^ 2 / w i :=
    Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le
  rw [block_identity hw x t, hsum] at hsecond
  have hb : 2 * t * (∑ i ∈ S, x i) - t ^ 2 * (h₀ - 1) ≤
      4 * h₀ ^ 2 / (h₀ - 1) - η := by linarith
  dsimp [t] at hb
  field_simp at hb
  have he := mul_le_mul_of_nonneg_left (abs_le.mp hfirst).1 h0.le
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 4 * h₀)]
  linarith

theorem constants :
    (2 : ℝ) * (0.624 + 0.0005) / (0.0005 / 2) + 1 = 4997 ∧
    (4 : ℝ) * (4997 / 2) + 4 = 9998 ∧
    (4 : ℝ) * (4997 / 2)^2 / (4997 / 2 - 1) = 9998 + 8 / 4995 := by
  norm_num

/-- The divisor exponent and constants used in the distinct-row test. -/
theorem grouped_constants :
    (0.624 + (312 : ℝ) / 875) / ((312 / 875) / 2) + 1 / 2 = 6 ∧
    (4 : ℝ) * 6 ^ 2 / (6 - 1) = 144 / 5 ∧
    ((6 : ℝ) - 1) / (4 * 6) = 5 / 24 ∧
    (0.0194 : ℝ) < 0.376 - 312 / 875 ∧
    (0.012 : ℝ) < 0.016 ∧ (0.016 : ℝ) < 0.018 ∧
    (0.018 : ℝ) < 0.0194 ∧ (0.018 : ℝ) < 0.24 / 8 := by
  norm_num

end
end GrossCrossings.Directional.CrossWeightedPrime
