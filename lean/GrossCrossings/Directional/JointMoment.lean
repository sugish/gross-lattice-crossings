import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The positive row criterion

Finite variational and contraction inequalities underlying (8)–(10) of
joint-moment-v21.md. The geometric and Fourier inputs are separate.
-/

namespace GrossCrossings.Directional.JointMoment

open Finset

noncomputable def score (a x : ℝ) : ℝ := (max x 0)^2 / (a + max x 0)

noncomputable def tilt (a x : ℝ) : ℝ := max x 0 / (a + max x 0)

theorem score_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ score a x :=
  div_nonneg (sq_nonneg _) (add_nonneg ha.le (le_max_right _ _))

theorem tilt_bounds {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ tilt a x ∧ tilt a x ≤ 1 := by
  have hd := add_pos_of_pos_of_nonneg ha (le_max_right x (0 : ℝ))
  exact ⟨div_nonneg (le_max_right _ _) hd.le, (div_le_one hd).mpr (by linarith)⟩

theorem score_at_tilt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    score a x = 2 * tilt a x * x - (tilt a x)^2 * (x + a) := by
  unfold score tilt
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    have hd : 0 < a + x := by linarith
    field_simp
    ring
  · rw [max_eq_right (le_of_not_ge hx)]
    ring

theorem variational {a t : ℝ} (ha : 0 < a) (x : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*t*x - t^2 * (x + a) ≤ score a x := by
  unfold score
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, le_div_iff₀ (by linarith : 0 < a + x)]
    linarith only [sq_nonneg (x - t*(a + x))]
  · have hc : 0 ≤ 2*t - t^2 := by nlinarith
    have hn := mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hx)
    rw [max_eq_right (le_of_not_ge hx)]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div]
    linarith only [hn, mul_nonneg (sq_nonneg t) ha.le]

theorem score_le_add {a x y e : ℝ} (ha : 0 < a) (he : 0 ≤ e) (h : x ≤ y + e) :
    score a x ≤ score a y + e := by
  obtain ⟨ht, ht'⟩ := tilt_bounds ha x
  have hc : 0 ≤ 2 * tilt a x - (tilt a x)^2 := by nlinarith
  have hc' : 2 * tilt a x - (tilt a x)^2 ≤ 1 := by
    linarith only [sq_nonneg (1 - tilt a x)]
  rw [score_at_tilt ha x]
  linarith only [variational ha y ht ht', mul_le_mul_of_nonneg_left h hc,
    mul_le_mul_of_nonneg_right hc' he]

theorem scalar_reverse {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ≤ score a x + Real.sqrt (a * score a x) := by
  let u := max x 0
  have hu : 0 ≤ u := le_max_right _ _
  have hd : 0 < a + u := by linarith
  have hsq : (u - score a x)^2 ≤ a * score a x := by
    change (u - u^2 / (a + u))^2 ≤ a * (u^2 / (a + u))
    field_simp
    linarith only [mul_nonneg ha.le (pow_nonneg hu 3)]
  have hb := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hb
  linarith only [hb, le_abs_self (u - score a x), show x ≤ u from le_max_left _ _]

variable {ι ν : Type*}

private theorem positive_cs (s : Finset ι) (f t : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, t i * f i)^2 ≤ (∑ i ∈ s, t i ^ 2 * f i) * ∑ i ∈ s, f i := by
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => t i * Real.sqrt (f i))
    (fun i => Real.sqrt (f i))
  have hprod (i : ι) : t i * Real.sqrt (f i) * Real.sqrt (f i) = t i * f i := by
    rw [mul_assoc, Real.mul_self_sqrt (hf i)]
  simp only [hprod, mul_pow, Real.sq_sqrt (hf _)] at hc
  exact hc

private theorem pointwise (s : Finset ι) (f t : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (z : ℝ) :
    (∑ i ∈ s, (2*t i * (f i * z) - t i ^ 2 * (f i * ∑ j ∈ s, f j))) ≤ z^2 := by
  have hid (i : ι) :
      2*t i * (f i * z) - t i ^ 2 * (f i * ∑ j ∈ s, f j)
      = t i * f i * (2*z) - (t i)^2 * f i * ∑ j ∈ s, f j := by ring
  simp only [hid, sum_sub_distrib, ← sum_mul]
  linarith only [positive_cs s f t hf, sq_nonneg ((∑ i ∈ s, t i * f i) - z)]

/-- Necessity. The hypothesis on each threshold permits a local correction of either sign. -/
theorem contraction (s : Finset ι) (p : Finset ν) (a b : ι → ℝ)
    (w z : ν → ℝ) (f : ν → ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hw : ∀ n ∈ p, 0 ≤ w n)
    (hf : ∀ n ∈ p, ∀ i, 0 ≤ f n i)
    (hb : ∀ i ∈ s, b i = ∑ n ∈ p, w n * (f n i * z n))
    (hd : ∀ i ∈ s, (∑ n ∈ p, w n * (f n i * ∑ j ∈ s, f n j)) ≤ b i + a i) :
    (∑ i ∈ s, score (a i) (b i)) ≤ ∑ n ∈ p, w n * (z n)^2 := by
  let t := fun i => tilt (a i) (b i)
  calc
    _ ≤ ∑ i ∈ s, ∑ n ∈ p, w n *
        (2*t i * (f n i * z n) - (t i)^2 * (f n i * ∑ j ∈ s, f n j)) := by
      refine sum_le_sum fun i hi => ?_
      have hc := mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg (t i))
      have he := congrArg (fun v : ℝ => 2*t i*v) (hb i hi)
      rw [score_at_tilt (ha i hi)]
      change 2*t i*b i - (t i)^2*(b i + a i) ≤ _
      rw [he]
      refine (sub_le_sub_left hc _).trans_eq ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun n hn => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (pointwise s (f n) t (hf n hn) (z n)) (hw n hn)

/-- Sufficiency. Arbitrary rows are allowed. -/
theorem row_reverse (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, b i) ≤ (∑ i ∈ s, score (a i) (b i)) +
        Real.sqrt ((∑ i ∈ s, a i) * ∑ i ∈ s, score (a i) (b i)) := by
  let v := fun i => score (a i) (b i)
  have hv : ∀ i ∈ s, 0 ≤ v i := fun i hi => score_nonneg (ha i hi) _
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (v i))
  have h₁ : (∑ i ∈ s, (Real.sqrt (a i))^2) = ∑ i ∈ s, a i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi).le
  have h₂ : (∑ i ∈ s, (Real.sqrt (v i))^2) = ∑ i ∈ s, v i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hv i hi)
  rw [h₁, h₂] at hc
  have h := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq_eq_abs] at h
  calc
    _ ≤ ∑ i ∈ s, (v i + Real.sqrt (a i) * Real.sqrt (v i)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← Real.sqrt_mul (ha i hi).le]
      exact scalar_reverse (ha i hi) _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add_right ((le_abs_self _).trans h) _

end GrossCrossings.Directional.JointMoment
