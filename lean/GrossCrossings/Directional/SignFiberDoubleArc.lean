import GrossCrossings.Directional.SignFiberDoubleRow
import GrossCrossings.Directional.SignFiberSignPairs

/-!
# An explicit bound near the origin for doubled sums

This closes the last estimate in §2 of `poisson-fiber-inputs.md`.
For radius v below the spacing of the unit grid the event is empty.
At and above that spacing the coprime-grid discrepancy is O(√v).
-/

namespace GrossCrossings.Directional.SignFiberDoubleArc

open Finset MeasureTheory Metric SignFiberSignPairs SignFiberDoubleRow
  SignFiberGrid SignFiberHorizontalCRT SignQuadruples
open scoped Classical
noncomputable section

/-- Indicator of the closed arc of radius v about zero. -/
def near (v : ℝ) (x : AddCircle (1 : ℝ)) : ℝ := if x ∈ closedBall 0 v then 1 else 0

/-- Probability under the uniform law of units of order n. -/
def unitProb (n : ℕ) (v : ℝ) :=
  (∑ a ∈ (range n).filter n.Coprime, near v (↑((a : ℝ) / n))) /
    ((range n).filter n.Coprime).card

theorem unit_zero {n : ℕ} (hn : 1 < n) {v : ℝ} (hv : v < 1 / n) :
    unitProb n v = 0 := by
  unfold unitProb
  rw [sum_eq_zero, zero_div]
  intro a ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have hlt := mem_range.mp ha
  have hpos : 0 < a := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst a
    simp only [Nat.coprime_zero_right] at hc
    omega
  have hb : 1 ≤ min a (n - a) := le_min hpos (by omega)
  have hh := AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := a) (n := n)
  rw [mul_one, one_mul, Nat.mod_eq_of_lt hlt] at hh
  unfold near
  apply if_neg
  rw [mem_closedBall, dist_zero_right, hh]
  exact not_le.mpr (hv.trans_le (div_le_div_of_nonneg_right
    (by exact_mod_cast hb) (by positivity)))

private theorem unit_error {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    |unitProb n v - 2*v| ≤ Real.sqrt 30 / Real.sqrt n := by
  have h := residue_arc_error hn (dvd_refl n) 0 v
  rw [residueLaw, real_empirical _ measurableSet_closedBall, Measure.real_def,
    AddCircle.volume_closedBall, min_eq_right (by linarith : 2*v ≤ 1),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*v), Fintype.card_coe] at h
  have he : residues n n = (range n).filter n.Coprime := by
    ext a
    simp only [residues, mem_filter, Nat.coprime_comm (m := n)]
  unfold unitProb
  rw [← he, ← Finset.sum_attach]
  exact h

/-- Uniform bound, including the spacing threshold and v = 0. -/
theorem unit_bound {n : ℕ} (hn : 1 < n) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    unitProb n v ≤ (2 + Real.sqrt 30) * Real.sqrt v := by
  by_cases h : v < 1 / n
  · rw [unit_zero hn h]
    positivity
  have he := (le_abs_self _).trans (unit_error (by omega : 0 < n) hv hv')
  have hs := Real.sqrt_le_sqrt (le_of_not_gt h)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hs
  have hb := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 30)
  rw [← mul_div_assoc, mul_one] at hb
  have hvv : v ≤ Real.sqrt v := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hv]
    nlinarith
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι] (N : ι → ℕ)
  (hN : ∀ i, 3 ≤ N i) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (σ : ι → Bool) (y : ∀ i, Point (N i))
  (hy : ∀ i, (2 : ℕ) • ordinate (y i) = 0)

include hN in
theorem reduced_gt_one : 1 < reduced (∏ i, N i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp : 0 < ∏ j, N j := prod_pos fun j _ => lt_of_lt_of_le (by decide) (hN j)
  have hQ := (hN i).trans (Nat.le_of_dvd hp (dvd_prod_of_mem N (mem_univ i)))
  by_contra! h
  have hle := Nat.mul_le_mul_left (Nat.gcd (∏ i, N i) 2) h
  rw [reduced, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), mul_one] at hle
  have := hle.trans (Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right _ _))
  omega

omit [Nonempty ι] in
/-- The actual conditional probability, expressed as a finite mean. -/
def probability (v : ℝ) :=
  (∑ x : GivenRows N y, near v ((2 : ℕ) • (∑ i, sign (σ i) •
      (↑(((x.val i).val.1 : ℝ) / N i) : AddCircle (1 : ℝ))))) /
    Fintype.card (GivenRows N y)

include hN hc hy

omit [Nonempty ι] in
theorem probability_eq (v : ℝ) :
    probability N σ y v = unitProb (reduced (∏ i, N i)) v := by
  have hp (i) : 0 < N i := lt_of_lt_of_le (by decide) (hN i)
  exact signed_doubled_mean N hp hc σ y
    (fun i => (multiple_zero (hp i) (y i) 2).mp (hy i)) (near v)

/-- The closed arc is empty below the reciprocal effective order. -/
theorem probability_zero {v : ℝ} (hv : v < 1 / (reduced (∏ i, N i) : ℝ)) :
    probability N σ y v = 0 := by
  rw [probability_eq N hN hc σ y hy, unit_zero (reduced_gt_one N hN) hv]

/-- Uniform over all fixed free rows, sign patterns and nonempty blocks. -/
theorem probability_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    probability N σ y v ≤ (2 + Real.sqrt 30) * Real.sqrt v := by
  rw [probability_eq N hN hc σ y hy]
  exact unit_bound (reduced_gt_one N hN) hv hv'

end

end GrossCrossings.Directional.SignFiberDoubleArc
