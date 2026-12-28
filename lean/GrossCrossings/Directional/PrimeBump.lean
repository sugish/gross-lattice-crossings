import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Simultaneous errors for a nonnegative bump and its square

The bounds concern finite sums. The proposed main terms and their
separation are inputs. The last two lemmas count pairs modulo three.
-/

namespace GrossCrossings.Directional.PrimeBump

open Finset

variable {ι κ : Type*}

/-- The omitted cross products in the square are all nonnegative. -/
theorem sum_sq_le (s : Finset ι) (φ : ι → ℝ) (hφ : ∀ i ∈ s, 0 ≤ φ i) :
    (∑ i ∈ s, φ i ^ 2) ≤ (∑ i ∈ s, φ i)^2 := by
  rw [sq (∑ i ∈ s, φ i), sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum hφ hi) (hφ i hi)

/-- The open error box cannot meet the region y ≤ x² with x ≥ 0. -/
theorem gap {x y a b r : ℝ} (hx : 0 ≤ x) (hxy : y ≤ x^2)
    (hsep : (a+r)^2 ≤ b-r) :
    r ≤ max |x-a| |y-b| := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  have hxa : x ≤ a+r := by linarith [(abs_lt.mp h₁).2]
  have hyb : b-r < y := by linarith [(abs_lt.mp h₂).1]
  exact (not_lt_of_ge (hxy.trans ((pow_le_pow_left₀ hx hxa 2).trans hsep))) hyb

theorem sum_gap (s : Finset ι) (φ : ι → ℝ) (hφ : ∀ i ∈ s, 0 ≤ φ i)
    {a b r : ℝ} (hsep : (a+r)^2 ≤ b-r) :
    r ≤ max |(∑ i ∈ s, φ i)-a| |(∑ i ∈ s, φ i^2)-b| :=
  gap (sum_nonneg hφ) (sum_sq_le s φ hφ) hsep

theorem squared_error (s : Finset ι) (φ : ι → ℝ) (hφ : ∀ i ∈ s, 0 ≤ φ i)
    {a b r : ℝ} (hr : 0 ≤ r) (hsep : (a+r)^2 ≤ b-r) :
    r^2 ≤ ((∑ i ∈ s, φ i)-a)^2 + ((∑ i ∈ s, φ i^2)-b)^2 := by
  rcases le_max_iff.mp (sum_gap s φ hφ hsep) with h | h
  · have ht := pow_le_pow_left₀ hr h 2
    rw [sq_abs] at ht
    exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have ht := pow_le_pow_left₀ hr h 2
    rw [sq_abs] at ht
    exact ht.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The same obstruction survives nonnegative averaging over a family. -/
theorem family_error (t : Finset κ) (s : κ → Finset ι)
    (φ : κ → ι → ℝ) (w a b r : κ → ℝ)
    (hφ : ∀ n ∈ t, ∀ i ∈ s n, 0 ≤ φ n i) (hw : ∀ n ∈ t, 0 ≤ w n)
    (hr : ∀ n ∈ t, 0 ≤ r n)
    (hsep : ∀ n ∈ t, (a n + r n)^2 ≤ b n - r n) :
    ∑ n ∈ t, w n * (r n)^2 ≤
      ∑ n ∈ t, w n * (((∑ i ∈ s n, φ n i)-a n)^2 +
        ((∑ i ∈ s n, φ n i^2)-b n)^2) :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (squared_error (s n) (φ n) (hφ n hn) (hr n hn) (hsep n hn)) (hw n hn)

/-- For e = ±1 the congruence has six solutions at p = 2, three at
p = 0 and none at p = 1, all residues taken modulo three. -/
theorem counts_mod_three : ∀ p e : ZMod 3, e ≠ 0 →
    ((univ : Finset (ZMod 3 × ZMod 3)).filter
      (fun z => 2*p - (z.1+e*z.2)^2 = 0)).card =
      if p = 2 then 6 else if p = 0 then 3 else 0 := by
  decide

theorem solvable_mod_three : ∀ p e : ZMod 3, p ≠ 0 → e ≠ 0 →
    ((∃ x y : ZMod 3, 2*p - (x+e*y)^2 = 0) ↔ p = 2) := by
  decide

end GrossCrossings.Directional.PrimeBump
