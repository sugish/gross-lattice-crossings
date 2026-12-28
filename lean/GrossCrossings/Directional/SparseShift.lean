import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Discarding sparse shifts from the weighted gap covariance

Each row is a finitely supported complex sequence on the integers.
The omitted shifts and the weight can vary with the row. Translation
is on the integers, so gaps of opposite signs may interact.
-/

noncomputable section
namespace GrossCrossings.Directional.SparseShift
open Finset
open scoped ComplexConjugate

variable {ι : Type*}

/-- Translation can move terms out of a support set but cannot add energy. -/
theorem translated (S : Finset ℤ) (z : ℤ → ℂ) (hz : ∀ p ∉ S, z p = 0) (r : ℤ) :
    (∑ p ∈ S, ‖z (p+r)‖^2) ≤ ∑ p ∈ S, ‖z p‖^2 := by
  let T := S.image (fun p => p+r)
  have hi : Set.InjOn (fun p : ℤ => p+r) S :=
    fun _ _ _ _ he => add_right_cancel he
  calc
    _ = ∑ p ∈ T, ‖z p‖^2 := (sum_image hi).symm
    _ ≤ ∑ p ∈ S ∪ T, ‖z p‖^2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      symm
      refine sum_subset subset_union_left fun p _ hp => ?_
      simp [hz p hp]

/-- The absolute cost at any single shift, before cancellation in p. -/
theorem single (S : Finset ℤ) (z : ℤ → ℂ) (hz : ∀ p ∉ S, z p = 0) (r : ℤ) :
    (∑ p ∈ S, ‖z (p+r) * conj (z p)‖) ≤ ∑ p ∈ S, ‖z p‖^2 := by
  have h : 2 * (∑ p ∈ S, ‖z (p+r) * conj (z p)‖) ≤
      (∑ p ∈ S, ‖z (p+r)‖^2) + ∑ p ∈ S, ‖z p‖^2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [Complex.norm_mul, Complex.norm_conj]
    linarith only [sq_nonneg (‖z (p+r)‖ - ‖z p‖)]
  linarith only [h, translated S z hz r]

/-- The sets of omitted shifts need only satisfy a row-by-row cardinality bound. -/
theorem sparse (I : Finset ι) (S R : ι → Finset ℤ) (z : ι → ℤ → ℂ)
    (hz : ∀ i ∈ I, ∀ p ∉ S i, z i p = 0) {L : ℝ}
    (hR : ∀ i ∈ I, ((R i).card : ℝ) ≤ L) :
    (∑ i ∈ I, ∑ r ∈ R i, ∑ p ∈ S i, ‖z i (p+r) * conj (z i p)‖) ≤
      L * ∑ i ∈ I, ∑ p ∈ S i, ‖z i p‖^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ _r ∈ R i, ∑ p ∈ S i, ‖z i p‖^2 :=
      sum_le_sum fun r _ => single (S i) (z i) (hz i hi) r
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hR i hi) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Weighted covariance of the discarded shifts, with both coordinates. -/
def covariance (I : Finset ι) (S R : ι → Finset ℤ) (z : ι → ℤ → ℂ)
    (w : ι → ℤ → ℝ) : ℂ :=
  ∑ i ∈ I, ∑ r ∈ R i, (w i r : ℂ) * ∑ p ∈ S i, z i (p+r) * conj (z i p)

theorem weighted (I : Finset ι) (S R : ι → Finset ℤ) (z : ι → ℤ → ℂ)
    (hz : ∀ i ∈ I, ∀ p ∉ S i, z i p = 0) {L : ℝ}
    (hR : ∀ i ∈ I, ((R i).card : ℝ) ≤ L)
    (w : ι → ℤ → ℝ) (hw : ∀ i ∈ I, ∀ r ∈ R i, |w i r| ≤ 1) :
    ‖covariance I S R z w‖ ≤ L * ∑ i ∈ I, ∑ p ∈ S i, ‖z i p‖^2 := by
  unfold covariance
  apply le_trans _ (sparse I S R z hz hR)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi r hr)).trans (norm_sum_le _ _)

/-- Both the real part used in (Gw) and the imaginary part have cost at most L D_w. -/
theorem fejer (I : Finset ι) (S R : ι → Finset ℤ) (z : ι → ℤ → ℂ)
    (hz : ∀ i ∈ I, ∀ p ∉ S i, z i p = 0) {L : ℝ}
    (hR : ∀ i ∈ I, ((R i).card : ℝ) ≤ L) {J : ℝ} (hJ : 0 < J)
    (hr : ∀ i ∈ I, ∀ r ∈ R i, 0 < (r : ℝ) ∧ (r : ℝ) < J) :
    let v := covariance I S R z (fun _ r => 1 - (r : ℝ)/J)
    max |v.re| |v.im| ≤ L * ∑ i ∈ I, ∑ p ∈ S i, ‖z i p‖^2 := by
  intro v
  apply (max_le (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm v)).trans
  refine weighted I S R z hz hR _ fun i hi r h => ?_
  obtain ⟨h₁, h₂⟩ := hr i hi r h
  have h₃ : (r : ℝ)/J < 1 := (div_lt_one hJ).mpr h₂
  rw [abs_of_nonneg (sub_nonneg.mpr h₃.le)]
  exact sub_le_self _ (div_nonneg h₁.le hJ.le)

end GrossCrossings.Directional.SparseShift
