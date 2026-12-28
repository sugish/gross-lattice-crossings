import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith

/-!
# The grouped quadratic Fourier estimate in the return theorem

We prove the discrete Parseval step and the separate costs of zero
and nonzero dual norms. The input bounds on individual Fourier masses
and the count of representations at each positive norm are external.
-/

namespace GrossCrossings.Directional.ReturnEnergy
open Finset
open scoped ComplexConjugate

variable {d : ℕ} [NeZero d]

private lemma char_conj (t : ZMod d) :
    conj (ZMod.stdAddChar (-t)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]
  simp

private lemma cnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval with counting measures on both sides and no prime hypothesis. -/
theorem parseval (f : ZMod d → ℂ) :
    (∑ j, ‖ZMod.dft f j‖ ^ 2) = (d : ℝ) * ∑ t, ‖f t‖ ^ 2 := by
  have inv (t : ZMod d) :
      (∑ j, ZMod.stdAddChar (j * t) * ZMod.dft f j) = (d : ℂ) * f t := by
    have h := congrFun (ZMod.dft.symm_apply_apply f) t
    simp only [ZMod.invDFT_apply, smul_eq_mul] at h
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    rw [← h, mul_inv_cancel_left₀ hd]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, cnorm]
  have expand (j : ZMod d) :
      conj (ZMod.dft f j) * ZMod.dft f j =
        ∑ t, conj (f t) * (ZMod.stdAddChar (j * t) * ZMod.dft f j) := by
    conv_lhs => lhs; arg 2; rw [ZMod.dft_apply]
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_eq_mul, map_mul, char_conj, mul_comm t j]
    ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, inv]
  ring

/-- Zero gets an independent quadratic allowance. On the remaining
fibres the product of an individual bound and the total mass suffices. -/
theorem grouped_energy (f : ZMod d → ℂ) (S : Finset (ZMod d))
    {Z H M : ℝ} (hzero : ‖f 0‖ ≤ Z) (hH : 0 ≤ H)
    (hpos : ∀ t, t ≠ 0 → ‖f t‖ ≤ H) (hmass : ∑ t, ‖f t‖ ≤ M) :
    (∑ j ∈ S, ‖ZMod.dft f j‖ ^ 2) ≤ (d : ℝ) * (Z ^ 2 + H * M) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _))
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : ∀ t, ‖f t‖ ^ 2 ≤ (if t = 0 then Z ^ 2 else 0) + H * ‖f t‖ := by
    intro t
    by_cases ht : t = 0
    · subst t
      rw [if_pos rfl]
      exact (pow_le_pow_left₀ (norm_nonneg _) hzero 2).trans
        (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg _)))
    · rw [if_neg ht, zero_add, sq]
      exact mul_le_mul_of_nonneg_right (hpos _ ht) (norm_nonneg _)
  apply le_trans (sum_le_sum (s := univ) fun i _ => h i)
  rw [sum_add_distrib, ← mul_sum]
  simpa using add_le_add_right (mul_le_mul_of_nonneg_left hmass hH) (Z ^ 2)


/-- The representation input is a bound on each nonzero fibre only.
The zero fibre can contain one term per binary block. No sign assumptions
are made on the complex coefficients. -/
theorem energy_of_multiplicity {ι : Type*} (L : Finset ι)
    (phase : ι → ZMod d) (w : ι → ℂ) (S : Finset (ZMod d))
    {Z H M : ℝ} {K : ℕ} (hzero : ∑ i ∈ L with phase i = 0, ‖w i‖ ≤ Z)
    (hH : 0 ≤ H) (hw : ∀ i ∈ L, ‖w i‖ ≤ H)
    (hK : ∀ t, t ≠ 0 → (L.filter fun i => phase i = t).card ≤ K)
    (hmass : ∑ i ∈ L, ‖w i‖ ≤ M) :
    (∑ j ∈ S, ‖ZMod.dft (fun t => ∑ i ∈ L with phase i = t, w i) j‖ ^ 2)
      ≤ (d : ℝ) * (Z ^ 2 + (K : ℝ) * H * M) := by
  refine grouped_energy _ S ((norm_sum_le _ _).trans hzero)
    (mul_nonneg (Nat.cast_nonneg K) hH) ?_ ?_
  · intro t ht
    calc
      _ ≤ ∑ i ∈ L with phase i = t, ‖w i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ L.filter (fun i => phase i = t), H :=
        sum_le_sum fun i hi => hw i (mem_filter.mp hi).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK _ ht)) hH
  · calc
      _ ≤ ∑ t, ∑ i ∈ L with phase i = t, ‖w i‖ :=
        sum_le_sum fun t _ => norm_sum_le _ _
      _ ≤ M := by rw [sum_fiberwise]; exact hmass

/-- Weighted spacing bound used when a uniform neighbour bound fails.
The first term uses the energy, the second the pointwise estimate. -/
theorem weighted_spacing {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (K E : ι → ℝ) {R U V W : ℝ}
    (hR : 0 ≤ R) (hE : ∀ i ∈ S, 0 ≤ E i) (hK : ∀ i ∈ S, K i ≤ R + E i)
    (hU : ∑ i ∈ S, ‖A i‖ ^ 2 ≤ U)
    (hV : ∀ i ∈ S, ‖A i‖ ≤ V) (hW : ∑ i ∈ S, E i ≤ W) :
    ∑ i ∈ S, K i * ‖A i‖ ^ 2 ≤ R * U + W * V ^ 2 := by
  calc
    _ ≤ ∑ i ∈ S, (R * ‖A i‖ ^ 2 + E i * V ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      apply le_trans (mul_le_mul_of_nonneg_right (hK _ hi) (sq_nonneg _))
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hV i hi) 2) (hE _ hi))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hU hR)
        (mul_le_mul_of_nonneg_right hW (sq_nonneg _))

end GrossCrossings.Directional.ReturnEnergy
