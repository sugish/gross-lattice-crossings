import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the return estimates to a power-saving exceptional set

The powers of R in (H4), (H5), and the bounds up to (H6) of
`paper/gross-minima/return-haar-v19.md`. The input is the deterministic,
first-moment and second-moment budgets, normalized by Th or (Th)^2.
Coefficients may absorb constants, logarithms and subpower losses.
The estimates that supply those budgets and the geometric bracketing
in (H6) are external.
-/

noncomputable section
namespace GrossCrossings.Directional.ReturnExponent

open Finset

/-- All three constraints matter. In particular z²h costs η/5 - β. -/
def admissible (β η : ℝ) : Prop :=
  0 < η ∧ η < min β (min (1 - β) (2 - 7 * β / 2)) / 100

def choice (α : ℝ) : ℝ :=
  min (3 * α) (min (1 - 3 * α) (2 - 7 * (3 * α) / 2)) / 200

variable {α β η R P N : ℝ}

theorem choose_exponent (ha : 0 < α) (hb : α < 4 / 21) :
    admissible (3 * α) (choice α) := by
  have h : 0 < min (3 * α) (min (1 - 3 * α) (2 - 7 * (3 * α) / 2)) := by
    rw [lt_min_iff, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  unfold admissible choice
  constructor <;> linarith only [h]

theorem admissible_iff : admissible β η ↔
    0 < η ∧ 100 * η < β ∧ 100 * η < 1 - β ∧ 100 * η < 2 - 7 * β / 2 := by
  rw [admissible, lt_div_iff₀ (by norm_num : (0 : ℝ) < 100),
    mul_comm η, lt_min_iff, lt_min_iff]

/-- Names refer to the unnormalized monomials after removing the common
scale Th for the low and omitted terms, and (Th)² for the variance. -/
inductive Cost
  | diagonal | parity | content
  | lowDiagonal | lowParity | lowBox | lowTail | lowEdge | lowCorner
  | omittedSquare | omittedInterval
  | smallDenominator | zeroNorm | positiveNorm | spacing

/-- R has exponent one, h has exponent -β, Y exponent η and z exponent η/10.
In particular H, U and B have exponents 1-β, 1-β/2 and 2-β. -/
def exponent (β η : ℝ) : Cost → ℝ
  | .diagonal => -β
  | .parity => -(1 - β / 2)
  | .content => η - (1 - β)
  | .lowDiagonal => 2 * (η / 10) - β
  | .lowParity => 3 * (η / 10) - (1 - β / 2)
  | .lowBox => 3 * (η / 10) - (1 - β)
  | .lowTail => 2 * (η / 10) - 2 * η
  | .lowEdge => 2 * (η / 10) - (1 - β) - η
  | .lowCorner => 2 * (η / 10) - 2 * (1 - β)
  | .omittedSquare => 2 * (η / 10) - η / 2
  | .omittedInterval => 2 * (η / 10) + (1 - (2 - β)) / 2
  | .smallDenominator => -(η / 10)
  | .zeroNorm => -(1 - β)
  | .positiveNorm => η - (2 - 7 * β / 2)
  | .spacing => -(2 - 3 * β)

/-- Removing the first upper constraint on η can make the H5 error grow. -/
theorem missing_constraint :
    ∃ β η : ℝ, 0 < β ∧ β < 4/7 ∧ 0 < η ∧
      η < min (1 - β) (2 - 7 * β / 2) / 100 ∧
      0 < exponent β η .lowDiagonal := by
  refine ⟨1/10000, 1/1000, ?_⟩
  norm_num [exponent, min_def]

theorem power_saving (ha : admissible β η) (c : Cost) :
    exponent β η c ≤ -(η / 10) := by
  obtain ⟨h, h₁, h₂, h₃⟩ := admissible_iff.mp ha
  cases c <;> simp only [exponent] <;> linarith

/-- Reserve half the weakest saving for the sum of the coefficients.
A weight of zero or an empty list of contributions is allowed. -/
def Budget (R β η N x : ℝ) : Prop :=
  ∃ (S : Finset Cost) (weight : Cost → ℝ),
    (∀ c ∈ S, 0 ≤ weight c) ∧
    (∑ c ∈ S, weight c) ≤ N * R ^ (η / 20) ∧
    x ≤ ∑ c ∈ S, weight c * R ^ exponent β η c

def threshold (R η : ℝ) : ℝ := R ^ (-(η / 100))

theorem threshold_le_one (hR : 1 ≤ R) (ha : admissible β η) :
    threshold R η ≤ 1 := by
  unfold threshold
  exact Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith only [ha.1])

/-- Every admissible budget costs at most N times the cube of the
exception threshold. Two powers can therefore go to Chebyshev. -/
theorem budget_bound {x : ℝ} (hR : 1 ≤ R) (ha : admissible β η)
    (hN : 0 ≤ N) (hb : Budget R β η N x) :
    x ≤ N * threshold R η ^ 3 := by
  obtain ⟨S, w, hw, hw', hx⟩ := hb
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  calc
    _ ≤ (∑ c ∈ S, w c) * R ^ (-(η / 10)) := by
      rw [sum_mul]
      apply hx.trans
      exact sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (power_saving ha c)) (hw c hc)
    _ ≤ N * R ^ (η / 20) * R ^ (-(η / 10)) :=
      mul_le_mul_of_nonneg_right hw' (Real.rpow_nonneg hr.le _)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_add hr]
      have ht : threshold R η ^ 3 =
          R ^ (-(η / 100) + -(η / 100) + -(η / 100)) := by
        rw [Real.rpow_add hr, Real.rpow_add hr]
        unfold threshold
        ring
      rw [ht]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith only [ha.1])) hN

/-- S can be just the primes in an interval, while N bounds the length of
the full interval. No lower bound for its number of primes is required. -/
theorem exceptional {ι : Type*} (S : Finset ι)
    (error low omitted high : ι → ℝ) (hR : 1 ≤ R) (ha : admissible β η)
    (hN : 0 ≤ N)
    (hsplit : ∀ i ∈ S, |error i| ≤ low i + |omitted i| + |high i|)
    (hlow : ∀ i ∈ S, Budget R β η 1 (low i))
    (homit : Budget R β η N (∑ i ∈ S, |omitted i|))
    (hhigh : Budget R β η N (∑ i ∈ S, (high i) ^ 2)) :
    ((S.filter fun i => 3 * threshold R η < |error i|).card : ℝ) ≤
      2 * N * threshold R η := by
  let t := threshold R η
  let bad := S.filter fun i => 3 * t < |error i|
  have ht : 0 < t := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hR) _
  have ht' : t ≤ 1 := threshold_le_one hR ha
  have hcube : t ^ 3 ≤ t := by
    calc
      _ = t * (t * t) := by ring
      _ ≤ t * (1 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul ht' ht' ht.le zero_le_one) ht.le
      _ = t := by ring
  have point : ∀ i ∈ bad, t ^ 2 ≤ t * |omitted i| + (high i) ^ 2 := by
    intro i hi
    obtain ⟨hiS, hiB⟩ := mem_filter.mp hi
    have hl : low i ≤ t := by
      simpa only [one_mul] using
        (budget_bound hR ha zero_le_one (hlow i hiS)).trans (by simpa only [one_mul] using hcube)
    by_cases ho : t ≤ |omitted i|
    · rw [sq]
      exact (mul_le_mul_of_nonneg_left ho ht.le).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have hh : t ≤ |high i| := by linarith only [hsplit i hiS, hiB, hl, ho]
      have hh' := pow_le_pow_left₀ ht.le hh 2
      rw [sq_abs] at hh'
      exact hh'.trans (le_add_of_nonneg_left (mul_nonneg ht.le (abs_nonneg _)))
  apply le_of_mul_le_mul_right _ (show 0 < t ^ 2 from pow_pos ht 2)
  calc
    _ = ∑ _i ∈ bad, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, (t * |omitted i| + (high i) ^ 2) := sum_le_sum point
    _ ≤ ∑ i ∈ S, (t * |omitted i| + (high i) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        add_nonneg (mul_nonneg ht.le (abs_nonneg _)) (sq_nonneg _)
    _ ≤ t * (N * t ^ 3) + N * t ^ 3 := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (budget_bound hR ha hN homit) ht.le)
        (budget_bound hR ha hN hhigh)
    _ ≤ 1 * (N * t ^ 3) + N * t ^ 3 := by
      exact add_le_add (mul_le_mul_of_nonneg_right ht'
        (mul_nonneg hN (pow_nonneg ht.le _))) le_rfl
    _ = 2 * N * threshold R η * t ^ 2 := by unfold t; ring

/-- In the prime variable the same allowance is P^(-η/300). -/
theorem prime_scale (hp : 0 < P) (η : ℝ) :
    threshold (P ^ (1 / 3 : ℝ)) η = P ^ (-(η / 300)) := by
  rw [threshold, ← Real.rpow_mul hp.le]
  congr 1
  ring

end GrossCrossings.Directional.ReturnExponent
