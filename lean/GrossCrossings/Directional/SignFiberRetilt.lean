import GrossCrossings.Directional.SignFiberTilt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A second exponential tilt of the free-sign count

For every finite list with positive denominators, multiplying the tilt
by exp t changes the mean by t times the original variance, up to an
explicit relative error. The variance at the new tilt stays controlled
by the old one. Neither estimate needs a lower bound on the variance.
-/

namespace GrossCrossings.Directional.SignFiberRetilt

open Real Finset SignFiberTilt

noncomputable section

variable {ι : Type*}

def A (I : Finset ι) (N : ι → ℝ) (w : ℝ) : ℝ :=
  ∑ i ∈ I, prob N w i

def V (I : Finset ι) (N : ι → ℝ) (w : ℝ) : ℝ :=
  ∑ i ∈ I, prob N w i * (1 - prob N w i)

private theorem coordinate (N : ι → ℝ) {i : ι} {w t : ℝ}
    (hN : 0 < N i) (hw : 0 < w) (ht : |t| ≤ 1/100) :
    let p := prob N w i
    let q := prob N (exp t*w) i
    q * (1-q) ≤ 2 * (p * (1-p)) ∧
      |q - p - t * (p * (1-p))| ≤ |t| * (p * (1-p)) / 40 := by
  intro p q
  let d := 1 + (exp t - 1) * p
  have hp : 0 ≤ p ∧ p ≤ 1 := prob_bounds hN.le hw
  have hv : 0 ≤ p * (1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have ht0 := abs_nonneg t
  have htail : |exp t - 1 - t| ≤ |t|/100 := by
    refine (abs_exp_sub_one_sub_id_le (ht.trans (by norm_num))).trans ?_
    rw [← sq_abs, sq]
    nlinarith only [mul_le_mul_of_nonneg_left ht ht0]
  have hb : |exp t - 1| ≤ 11/1000 := by
    calc
      _ = |exp t - 1 - t + t| := by rw [sub_add_cancel]
      _ ≤ |exp t - 1 - t| + |t| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hd : |d - 1| ≤ 11/1000 := by
    rw [show d-1 = (exp t - 1)*p by unfold d; ring, abs_mul, abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.2).trans hb
  have hd' : 98/100 ≤ d := by linarith only [(abs_le.mp hd).1]
  have hd0 : 0 < d := by linarith
  have hq : q = exp t * p / d := by
    rw [eq_div_iff hd0.ne']
    unfold d q p prob
    field_simp
    ring
  constructor
  · have he : exp t / d^2 ≤ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < d^2)).mpr
      nlinarith only [(abs_le.mp hb).2,hd',sq_nonneg (d-98/100)]
    calc
      _ = exp t / d^2 * (p * (1-p)) := by
        rw [hq]
        field_simp
        unfold d
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he hv
  · have he : |(exp t - 1 - t) - t * (d - 1)| / d ≤ |t| / 40 := by
      apply (div_le_iff₀ hd0).mpr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [htail,mul_le_mul_of_nonneg_left hd ht0,
        mul_le_mul_of_nonneg_left hd' ht0,ht0]
    calc
      _ = |((exp t - 1 - t) - t * (d - 1)) / d * (p * (1-p))| := by
        congr 1
        rw [hq]
        field_simp
        unfold d
        ring
      _ = |(exp t - 1 - t) - t * (d - 1)| / d * (p * (1-p)) := by
        rw [abs_mul, abs_div, abs_of_nonneg hv, abs_of_pos hd0]
      _ ≤ |t| / 40 * (p * (1-p)) := mul_le_mul_of_nonneg_right he hv
      _ = _ := by ring

/-- Finite retilting bounds, with constants valid for both signs of t. -/
theorem bounds (I : Finset ι) (N : ι → ℝ) {w t : ℝ}
    (hN : ∀ i ∈ I, 0 < N i) (hw : 0 < w) (ht : |t| ≤ 1/100) :
    V I N (exp t*w) ≤ 2*V I N w ∧
      |A I N (exp t*w) - A I N w - t*V I N w| ≤ |t| * V I N w / 40 := by
  unfold V A
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i hi => (coordinate N (hN i hi) hw ht).1
  · rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, Finset.sum_div]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
      (coordinate N (hN i hi) hw ht).2)

end
end GrossCrossings.Directional.SignFiberRetilt
