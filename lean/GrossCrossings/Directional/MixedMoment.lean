import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite inequalities for the mixed moment

The analytic estimates and the arithmetic construction of many shared
diagonals are paper inputs. No independence of the indices is assumed.
-/

namespace GrossCrossings.Directional.MixedMoment

open Finset

variable {ι : Type*}

/-- A weighted criterion for an upper bound on the signed sum. -/
theorem weighted_upper (s : Finset ι) (v w : ι → ℝ) {B M : ℝ}
    (hw : ∀ i ∈ s, 0 < w i)
    (hb : ∑ i ∈ s, w i ≤ B)
    (hm : ∑ i ∈ s, (max (v i) 0) ^ 2 / w i ≤ M) :
    (max (∑ i ∈ s, v i) 0) ^ 2 ≤ B * M := by
  let a := fun i => Real.sqrt (w i)
  let b := fun i => max (v i) 0 / a i
  have hi : ∀ i ∈ s, a i * b i = max (v i) 0 := by
    intro i h
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw i h)).ne'
  have hsum : max (∑ i ∈ s, v i) 0 ≤ ∑ i ∈ s, a i * b i := by
    rw [sum_congr rfl hi]
    exact max_le (sum_le_sum fun i _ => le_max_left _ _)
      (sum_nonneg fun i _ => le_max_right _ _)
  have h₁ : ∑ i ∈ s, a i ^ 2 ≤ B := by
    refine le_trans (sum_le_sum fun i h => ?_) hb
    exact (Real.sq_sqrt (hw i h).le).le
  have h₂ : ∑ i ∈ s, b i ^ 2 ≤ M := by
    refine le_trans (sum_le_sum fun i h => ?_) hm
    simp only [b, a, div_pow, Real.sq_sqrt (hw i h).le, le_refl]
  calc
    _ ≤ (∑ i ∈ s, a i * b i) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hsum 2
    _ ≤ _ := (sum_mul_sq_le_sq_mul_sq s a b).trans
      (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _)
        ((sum_nonneg fun _ _ => sq_nonneg _).trans h₁))

/-- A signed surplus on any selected set forces a positive-part second moment. -/
theorem surplus_lower (s : Finset ι) (v : ι → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hs : K ≤ ∑ i ∈ s, v i) :
    K ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (max (v i) 0) ^ 2 := by
  refine (pow_le_pow_left₀ hK (hs.trans (le_max_left _ 0)) 2).trans ?_
  exact weighted_upper s v (fun _ => 1) (fun _ _ => zero_lt_one) (by simp) (by simp)

/-- Swapping the last two coordinates preserves the ternary determinant. -/
theorem swap_identity (a b u x y l : ℤ) :
    (a*b-u^2)*l - (b*x^2-2*u*x*y+a*y^2) =
    (a*l-x^2)*b - (l*u^2-2*x*u*y+a*y^2) := by ring

/-- Young's inequality for removal of low frequencies, in squared norm. -/
theorem remove_low {F L e : ℝ} (he : 0 ≤ e) :
    e * (1-e) * F^2 ≤ e * (F-L)^2 + L^2 := by
  linarith only [sq_nonneg (e*F-L), mul_nonneg he (sq_nonneg L)]

/-- The signed surplus persists after low-frequency removal. A and G are
sums of squared norms before and after removal, B and D are the corresponding
diagonals, L is the low energy and K is the original surplus. -/
theorem survives {A G B D L K e : ℝ}
    (he : 0 < e) (he' : e ≤ 1)
    (hfull : B + K ≤ A) (hdiag : D ≤ B)
    (hremove : e * (1-e) * A ≤ e * G + L)
    (hsmall : e * (B + K) ≤ K / 4) (hlow : L ≤ e * K / 4) :
    K / 2 ≤ G - D := by
  apply le_of_mul_le_mul_left _ he
  have h₁ := mul_le_mul_of_nonneg_left hfull
    (mul_nonneg he.le (sub_nonneg.mpr he'))
  have h₂ := mul_le_mul_of_nonneg_left hdiag he.le
  have h₃ := mul_le_mul_of_nonneg_left hsmall he.le
  linarith only [h₁, h₂, h₃, hremove, hlow]

/-- The unweighted obstruction grows faster than the proposed moment
scale for beta > 4/5. The second inequality tracks the low-frequency cost. -/
theorem exponent_test {β t : ℝ} (ht : 0 < t)
    (h : 2 + 3*t < (5/2 + 3*t)*β) (hb : β < 6/7) :
    1 - β/2 < -1 + 2*β ∧ 2 - 5*β/2 + 3*t*(1-β) < 0 ∧
      (-1 + 2*β) - (1-β) < 1 - β/2 := by
  have hpos := mul_pos ht (show 0 < 1-β by linarith)
  constructor
  · linarith
  constructor <;> linarith

/-- For every smaller shared-diagonal weight and every lower target r,
the same construction violates the moment condition at some beta above r. -/
theorem weight_needed {t κ r : ℝ} (ht : t < 1/3) (hk : κ < 1) (hr : r < 6/7) :
    ∃ β : ℝ, r < β ∧ β < 6/7 ∧ 2 + 3*t < (5/2 + 3*t)*β ∧
      0 < -2 + 5*β/2 - κ*(1-β) := by
  let e := min ((6/7-r)/2) (min ((1-3*t)/49) ((1-κ)/49))
  have he : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have he₁ : e ≤ (6/7-r)/2 := min_le_left _ _
  have he₂ : e ≤ (1-3*t)/49 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : e ≤ (1-κ)/49 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨6/7-e, by linarith, by linarith, ?_, ?_⟩
  · linarith [mul_pos he (show 0 < 1-3*t by linarith)]
  · linarith [mul_pos he (sub_pos.mpr hk)]

end GrossCrossings.Directional.MixedMoment
