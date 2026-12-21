import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bound for repeated prime powers

For each prime the ratio is at most 3/4. The sum over all integers
at least two is bounded by telescoping inverse square roots.
-/

namespace GrossCrossings.Directional.FrobeniusRepeated

private theorem ratio_sum (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ 3 / 4) (n : ℕ) :
    (∑ j ∈ Finset.range n, t^j) ≤ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, pow_zero]
    nlinarith only [mul_le_mul_of_nonneg_right ih ht, hle]

private theorem one_prime (p n : ℕ) (hp : 2 ≤ p) :
    (∑ j ∈ Finset.range n, (if 1 ≤ j then Real.exp (j * Real.log p / 2) else 0) /
        (p:ℝ)^(j+1)) ≤ 4 / ((p : ℝ) * Real.sqrt p) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p : ℝ) := by linarith
  have hs := Real.sqrt_pos.mpr hp'
  have hsq := Real.sq_sqrt hp'.le
  have he : Real.exp (Real.log p / 2) = Real.sqrt p := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hp'.le (Real.exp_pos _).le).2
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hp']
  have ht : 1 / Real.sqrt p ≤ 3 / 4 := by
    have h₁ : (4 : ℝ) / 3 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hs]
    linarith
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [show ¬(1 : ℕ) ≤ 0 by decide, if_false, zero_div, add_zero, Nat.succ_le_succ,
      Nat.zero_le, if_true]
    calc
      _ = (∑ i ∈ Finset.range n, (1 / Real.sqrt p)^i) / ((p : ℝ) * Real.sqrt p) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [mul_div_assoc, Real.exp_nat_mul, he]
        generalize Real.sqrt p = a at hs hsq ⊢
        rw [← hsq]
        simp only [one_div, inv_pow]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (ratio_sum _ (by positivity) ht n) (by positivity)

private theorem telescope_step (x : ℝ) (h : 2 ≤ x) :
    4 / (x * Real.sqrt x) ≤ -8 / Real.sqrt x - -8 / Real.sqrt (x-1) := by
  have hx : 0 < x := by linarith
  have hx' : 0 < x-1 := by linarith
  have ha := Real.sqrt_pos.mpr hx
  have hb := Real.sqrt_pos.mpr hx'
  have hba := Real.sqrt_le_sqrt (show x-1 ≤ x by linarith)
  have h₀ : (Real.sqrt x - Real.sqrt (x-1)) *
      (Real.sqrt x + Real.sqrt (x-1)) = 1 := by
    nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt hx'.le]
  have h₁ : Real.sqrt (x-1) * (Real.sqrt x + Real.sqrt (x-1)) ≤ 2 * x := by
    nlinarith only [mul_le_mul_of_nonneg_right hba ha.le, Real.sq_sqrt hx.le,
      Real.sq_sqrt hx'.le]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hba)
  rw [← mul_assoc, mul_comm (_ - _), mul_assoc, h₀, mul_one] at h₂
  field_simp
  linarith only [h₂]

/-- The bound holds for arbitrary, prime-dependent finite cutoffs. -/
theorem repeated_bound (q : ℕ) (N : ℕ → ℕ) :
    (∑ p ∈ q.primeFactors, ∑ j ∈ Finset.range (N p),
        (if 1 ≤ j then Real.exp (j * Real.log p / 2) else 0) / (p:ℝ)^(j+1)) ≤ 12 := by
  let f (i : ℕ) : ℝ := -8 / Real.sqrt ((i : ℝ) - 1)
  have sub : q.primeFactors ⊆ Finset.Ico 2 (q+2) := by
    intro p hp
    exact Finset.mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) (by omega)⟩
  calc
    _ ≤ ∑ p ∈ q.primeFactors, 4 / ((p : ℝ) * Real.sqrt p) :=
      Finset.sum_le_sum fun p hp => one_prime p (N p) (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ ∑ p ∈ Finset.Ico 2 (q+2), 4 / ((p : ℝ) * Real.sqrt p) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ p ∈ Finset.Ico 2 (q+2), (f (p+1) - f p) := by
      refine Finset.sum_le_sum ?_
      intro p hp
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp hp).1
      simpa only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        telescope_step p h
    _ = f (q+2) - f 2 := Finset.sum_Ico_sub f (by omega)
    _ ≤ 12 := by
      have he : f 2 = -8 := by norm_num [f]
      have hn : f (q+2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
      linarith

end GrossCrossings.Directional.FrobeniusRepeated
