import GrossCrossings.Directional.ThreeScoreSquare
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Basic

/-!
# One pivot and the perfect score control all higher factorial moments

Use two arbitrary finite samples, possibly with different weights and sizes.
The width of the interval between the perfect score and the pivot is needed
only for the reference sample. The pivot is `K = R+1` in the selection rule.
-/

namespace GrossCrossings.Directional.ThreeSandwich

open ThreeScoreSquare Asymptotics Filter

noncomputable section

variable {M Y K r : ℕ}

/-- The last normalized factorial score is exactly the perfect-score indicator. -/
theorem last (hY : Y ≤ M) : Z M Y M = if Y = M then 1 else 0 := by
  by_cases h : Y = M
  · rw [if_pos h, h, perfect le_rfl]
  · rw [if_neg h, Z, Nat.descFactorial_of_lt (lt_of_le_of_ne hY h), Nat.cast_zero, zero_div]

/-- Every count scores between the indicator and the pivot, including
counts below the moment order and both ends of the order interval. -/
theorem squeeze (hY : Y ≤ M) (hK : K ≤ r) (hr : r ≤ M) :
    (if Y = M then (1 : ℝ) else 0) ≤ Z M Y r ∧ Z M Y r ≤ Z M Y K := by
  rw [← last hY]
  exact ⟨antitone hY hr le_rfl, antitone hY hK hr⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted mass of perfect counts. -/
def perfectMass (M : ℕ) (w : ι → ℝ) (y : ι → ℕ) : ℝ :=
  ∑ i, w i * (if y i = M then 1 else 0)

/-- Weighted normalized moment. -/
def mean (M : ℕ) (w : ι → ℝ) (y : ι → ℕ) (r : ℕ) : ℝ :=
  ∑ i, w i * Z M (y i) r

/-- Weighted raw factorial moment. -/
def moment (w : ι → ℝ) (y : ι → ℕ) (r : ℕ) : ℝ :=
  ∑ i, w i * ((y i).descFactorial r : ℝ)

variable {w : ι → ℝ} {y : ι → ℕ} {v : κ → ℝ} {x : κ → ℕ}

theorem mean_squeeze (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, y i ≤ M)
    (hK : K ≤ r) (hr : r ≤ M) :
    perfectMass M w y ≤ mean M w y r ∧ mean M w y r ≤ mean M w y K :=
  ⟨Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (squeeze (hy i) hK hr).1 (hw i)),
   Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (squeeze (hy i) hK hr).2 (hw i))⟩

theorem moment_eq (w : ι → ℝ) (y : ι → ℕ) (hr : r ≤ M) :
    moment w y r = (M.descFactorial r : ℝ) * mean M w y r := by
  unfold moment mean Z
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_div_cancel₀ _ (denominator_pos hr).ne']

/-- The reference sample `(v,x)` supplies the width. The two endpoint
discrepancies enter as a maximum, with no loss depending on the order. -/
theorem high (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, y i ≤ M)
    (hv : ∀ j, 0 ≤ v j) (hx : ∀ j, x j ≤ M) (hK : K ≤ r) (hr : r ≤ M) :
    |mean M w y r - mean M v x r| ≤
      mean M v x K - perfectMass M v x +
        max |mean M w y K - mean M v x K| |perfectMass M w y - perfectMass M v x| := by
  obtain ⟨hl, hu⟩ := mean_squeeze hw hy hK hr
  obtain ⟨hl', hu'⟩ := mean_squeeze hv hx hK hr
  apply abs_le.mpr
  constructor
  · have h := (neg_le_abs (perfectMass M w y - perfectMass M v x)).trans
      (le_max_right |mean M w y K - mean M v x K| _)
    linarith only [hl, hu', h]
  · have h := (le_abs_self (mean M w y K - mean M v x K)).trans
      (le_max_left _ |perfectMass M w y - perfectMass M v x|)
    linarith only [hu, hl', h]

/-- The raw discrepancy has the same common bound multiplied by `(M)_r`. -/
theorem high_raw (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, y i ≤ M)
    (hv : ∀ j, 0 ≤ v j) (hx : ∀ j, x j ≤ M) (hK : K ≤ r) (hr : r ≤ M) :
    |moment w y r - moment v x r| ≤
      (M.descFactorial r : ℝ) * (mean M v x K - perfectMass M v x +
        max |mean M w y K - mean M v x K| |perfectMass M w y - perfectMass M v x|) := by
  rw [moment_eq w y hr, moment_eq v x hr, ← mul_sub, abs_mul,
    abs_of_pos (denominator_pos hr)]
  exact mul_le_mul_of_nonneg_left (high hw hy hv hx hK hr) (denominator_pos hr).le

/-- Uniform little-oh in all orders `K ≤ r ≤ M`. Both samples may change
with the parameter; the filter may include the test radius. The eventual
index is chosen before the order. No positivity of the scale is needed. -/
theorem uniform_high {α : Type*} {l : Filter α}
    {I J : α → Type*} [∀ m, Fintype (I m)] [∀ m, Fintype (J m)]
    {W : ∀ m, I m → ℝ} {Y : ∀ m, I m → ℕ}
    {V : ∀ m, J m → ℝ} {X : ∀ m, J m → ℕ}
    {M K : α → ℕ} {a : α → ℝ}
    (hw : ∀ᶠ m in l, ∀ i, 0 ≤ W m i) (hy : ∀ᶠ m in l, ∀ i, Y m i ≤ M m)
    (hv : ∀ᶠ m in l, ∀ j, 0 ≤ V m j) (hx : ∀ᶠ m in l, ∀ j, X m j ≤ M m)
    (hwidth : (fun m => mean (M m) (V m) (X m) (K m) -
      perfectMass (M m) (V m) (X m)) =o[l] a)
    (hupper : (fun m => mean (M m) (W m) (Y m) (K m) -
      mean (M m) (V m) (X m) (K m)) =o[l] a)
    (hlower : (fun m => perfectMass (M m) (W m) (Y m) -
      perfectMass (M m) (V m) (X m)) =o[l] a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in l, ∀ r : ℕ, K m ≤ r → r ≤ M m →
      |moment (W m) (Y m) r - moment (V m) (X m) r| ≤
        ε * ((M m).descFactorial r : ℝ) * |a m| := by
  have he := half_pos hε
  filter_upwards [hw, hy, hv, hx, hwidth.def he, hupper.def he, hlower.def he]
    with m hw' hy' hv' hx' h₀ h₁ h₂ r hK hr
  simp only [Real.norm_eq_abs] at h₀ h₁ h₂
  refine (high_raw hw' hy' hv' hx' hK hr).trans ?_
  have heq : ε * ((M m).descFactorial r : ℝ) * |a m| =
      ((M m).descFactorial r : ℝ) * (ε / 2 * |a m| + ε / 2 * |a m|) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((le_abs_self _).trans h₀) (max_le h₁ h₂)) (Nat.cast_nonneg _)

end

end GrossCrossings.Directional.ThreeSandwich
