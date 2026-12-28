import GrossCrossings.Directional.ReturnEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An exact finite form of the signed close-pair reduction. -/

namespace GrossCrossings.Directional.SignedGap

open Finset
open scoped ComplexConjugate Real

noncomputable section
variable {d : ℕ} [NeZero d] {ι : Type*} (L : Finset ι)
variable (x : ι → ZMod d) (a : ι → ℂ) (B : Finset (ZMod d))

def hit (t : ZMod d) (i : ι) : ℂ :=
  if t - x i ∈ B then a i else 0

def signal (t : ZMod d) : ℂ := ∑ i ∈ L, hit x a B t i

def phase (k : ZMod d) : ℂ :=
  ∑ i ∈ L, ZMod.stdAddChar (-(x i * k)) * a i

def multiplier (k : ZMod d) : ℂ :=
  ∑ j ∈ B, ZMod.stdAddChar (-(j * k))

def overlap (i j : ι) : ℕ :=
  #{t : ZMod d | t - x i ∈ B ∧ t - x j ∈ B}

def cross : ℝ :=
  ∑ i ∈ L, ∑ j ∈ L,
    if x i = x j then 0 else (overlap x B i j : ℝ) * (a i * conj (a j)).re

def equal : ℝ :=
  ∑ i ∈ L, ∑ j ∈ L,
    if x i = x j then (B.card : ℝ) * (a i * conj (a j)).re else 0

theorem transform (k : ZMod d) :
    ZMod.dft (signal L x a B) k = multiplier B k * phase L x a k := by
  classical
  rw [ZMod.dft_apply, phase, mul_sum]
  simp only [signal, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (x i))]
  simp only [Equiv.coe_addRight, hit, add_sub_cancel_right, mul_ite, mul_zero]
  rw [← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, multiplier, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc]

theorem self_overlap {i j : ι} (h : x i = x j) :
    overlap x B i j = B.card := by
  simp only [overlap,h,and_self]
  apply card_bij' (fun t _ => t - x j) (fun z _ => z + x j)
  · simp
  · simp
  · simp
  · simp

theorem energy :
    (∑ t, ‖signal L x a B t‖ ^ 2) = equal L x a B + cross L x a B := by
  classical
  have hn (t : ZMod d) :
      ‖signal L x a B t‖ ^ 2 =
        ∑ i ∈ L, ∑ j ∈ L, (hit x a B t i * conj (hit x a B t j)).re := by
    have h (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h]
    simp only [signal, map_sum, sum_mul, mul_sum, Complex.re_sum]
    rw [sum_comm]
  simp_rw [hn]
  rw [sum_comm, equal, cross, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hi (t : ZMod d) :
      (hit x a B t i * conj (hit x a B t j)).re =
        if t - x i ∈ B ∧ t - x j ∈ B then (a i * conj (a j)).re else 0 := by
    by_cases hi : t - x i ∈ B <;> by_cases hj : t - x j ∈ B <;> simp [hit,hi,hj]
  simp_rw [hi]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases e : x i = x j
  · rw [if_pos e, if_pos e, add_zero, ← self_overlap x B e]
    rfl
  · rw [if_neg e, if_neg e, zero_add]
    rfl

theorem signed_bound (I : Finset (ZMod d)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k ∈ I, r ≤ ‖multiplier B k‖) :
    r ^ 2 * (∑ k ∈ I, ‖phase L x a k‖ ^ 2) ≤
      (d : ℝ) * (equal L x a B + cross L x a B) := by
  rw [← energy, ← ReturnEnergy.parseval, mul_sum]
  refine le_trans (b := ∑ k ∈ I, ‖ZMod.dft (signal L x a B) k‖ ^ 2) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro k hk
  rw [transform, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (h k hk) 2) (sq_nonneg _)

end
end GrossCrossings.Directional.SignedGap
