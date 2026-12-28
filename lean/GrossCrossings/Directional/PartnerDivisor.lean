import GrossCrossings.Directional.PartnerMultiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Uniform divisor estimates for the partner boxes

We use the prime-power formula for the number of divisors. For fixed
positive ε, every sufficiently large prime p satisfies 2 ≤ p^ε. This
absorbs the full divisor factor k+1 for p^k. Only the finite set of
smaller primes costs a constant, paid once per prime.
-/

namespace GrossCrossings.Directional.PartnerDivisor

open Finset PartnerMultiplicity DiagonalTrace

private theorem count_prod {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ)+1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

private theorem cast_power_prod (s : Finset ℕ) (k : ℕ → ℕ) (ε : ℝ) :
    (∏ p ∈ s, ((p:ℝ)^ε)^k p) = ((↑(∏ p ∈ s, p^k p) : ℝ))^ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,prod_insert hp,ih,Nat.cast_mul,Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm ε]

private theorem local_power (k : ℕ) {C q : ℝ}
    (hc : 1 ≤ C) (hq : 1 ≤ q) (h : 1 ≤ C*(q-1)) :
    (k:ℝ)+1 ≤ C*q^k := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have hs : 1 ≤ C*(q-1)*q^k := one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hq)
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,hs]

private theorem local_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ p : ℕ, 2 ≤ p → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (if p < P then C else 1) * ((p:ℝ)^ε)^k := by
  let q := (2:ℝ)^ε
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hε
  let C := 1 + (q-1)⁻¹
  have hi : 0 < (q-1)⁻¹ := inv_pos.mpr (sub_pos.mpr hq)
  have hc : 1 ≤ C := le_add_of_nonneg_right hi.le
  have hbase : 1 ≤ C*(q-1) := by
    dsimp only [C]
    rw [add_mul,inv_mul_cancel₀ (sub_pos.mpr hq).ne']
    linarith only [hq]
  obtain ⟨P,hP⟩ := exists_nat_gt ((2:ℝ)^ε⁻¹)
  refine ⟨P,C,hc,?_⟩
  intro p hp k
  have hp' : q ≤ (p:ℝ)^ε := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  by_cases hs : p < P
  · rw [if_pos hs]
    exact local_power k hc (hq.le.trans hp')
      (hbase.trans (mul_le_mul_of_nonneg_left (show q-1 ≤ (p:ℝ)^ε-1 by linarith only [hp'])
        (by linarith only [hc])))
  · rw [if_neg hs]
    have hh : (2:ℝ)^ε⁻¹ ≤ (p:ℝ) := hP.le.trans (Nat.cast_le.mpr (le_of_not_gt hs))
    have h2 : 2 ≤ (p:ℝ)^ε := by
      have ht := Real.rpow_le_rpow (by positivity) hh hε.le
      rwa [Real.rpow_inv_rpow (by norm_num) hε.ne'] at ht
    exact local_power k le_rfl (hq.le.trans hp') (by linarith only [h2])

private theorem finite_cost (s : Finset ℕ) (P : ℕ) {C : ℝ} (hc : 1 ≤ C) :
    (∏ p ∈ s, if p < P then C else 1) ≤ C^P := by
  rw [← prod_filter,prod_const]
  apply pow_le_pow_right₀ hc
  have hs : (s.filter fun p => p < P) ⊆ range P :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  simpa only [card_range] using card_le_card hs


/-- The global constant depends only on ε. The convention τ(0)=0
in Mathlib lets the same statement include n = 0. -/
theorem divisor_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨P,C,hC,hloc⟩ := local_uniform hε
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C^P,by positivity,?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity
  rw [count_prod hn]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then C else 1) *
        ((p:ℝ)^ε)^(n.factorization p) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      exact hloc p (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = (∏ p ∈ n.primeFactors, if p < P then C else 1) * (n:ℝ)^ε := by
      rw [prod_mul_distrib,cast_power_prod n.primeFactors (fun p => n.factorization p),
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := mul_le_mul_of_nonneg_right (finite_cost _ _ hC) (by positivity)

/-- Uniform over the entire initial interval of divisor arguments. -/
theorem tauMax_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, (tauMax L : ℝ) ≤ C * (L:ℝ)^ε := by
  obtain ⟨C,hC,hcount⟩ := divisor_subpower hε
  refine ⟨C,hC,?_⟩
  intro L
  have hb : tauMax L ≤ ⌊C * (L:ℝ)^ε⌋₊ := by
    apply Finset.sup_le
    intro n hn
    exact Nat.le_floor ((hcount n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_Icc.mp hn).2) hε.le) hC.le))
  exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))

/-- The exponent is ε rather than 2ε for the integer box. -/
theorem box_tau {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : ℕ, H ≤ R →
      (tauMax ((R+H)^2) : ℝ) ≤ C * (R:ℝ)^ε := by
  obtain ⟨C,hC,hmax⟩ := tauMax_subpower (half_pos hε)
  refine ⟨C * (2:ℝ)^ε,by positivity,?_⟩
  intro R H hh
  calc
    _ ≤ C * (((((R+H)^2 : ℕ)) : ℝ))^(ε/2) := hmax _
    _ = C * (((R+H : ℕ) : ℝ))^ε := by
      rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (ε/2) = ε by push_cast; ring]
    _ ≤ C * (2*(R:ℝ))^ε := by
      have hu : ((R+H : ℕ) : ℝ) ≤ 2*(R:ℝ) := by
        exact_mod_cast (show R+H ≤ 2*R by omega)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu hε.le) hC.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),mul_assoc]


/-- One constant works for every integer centre, both widths, all
subsets of the box and every finite set of determinant labels. -/
theorem box_second_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H U : ℕ, H < R → ∀ (P : Finset Block) (S : Finset ℕ),
      P ⊆ box R H U →
      (∑ D ∈ S, (mult P D : ℝ)^2) ≤ C * (R:ℝ)^ε *
        ((2*(H:ℝ)+1)^2 * (2*(U:ℝ)+1) + (2*(H:ℝ)+1)^4) := by
  obtain ⟨C,hC,hmax⟩ := box_tau hε
  refine ⟨2*C,by positivity,?_⟩
  intro R H U hR P S hp
  have hx := Nat.cast_le (α := ℝ) |>.mpr (box_moments hR P S hp).2
  push_cast at hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmax R H hR.le) (by norm_num)

/-- The paper scale H²U + H⁴, with no logarithmic factor. -/
theorem box_moment_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H U : ℕ, H < R → 1 ≤ H → 1 ≤ U →
      ∀ (P : Finset Block) (S : Finset ℕ), P ⊆ box R H U →
      (∑ D ∈ S, (mult P D : ℝ)^2) ≤
        C * (R:ℝ)^ε * ((H:ℝ)^2 * U + (H:ℝ)^4) := by
  obtain ⟨C,hC,hbox⟩ := box_second_subpower hε
  refine ⟨81*C,by positivity,?_⟩
  intro R H U hR hH hU P S hp
  have hx : 2*(H:ℝ)+1 ≤ 3*H := by
    linarith only [show (1:ℝ) ≤ H by exact_mod_cast hH]
  have hy : 2*(U:ℝ)+1 ≤ 3*U := by
    linarith only [show (1:ℝ) ≤ U by exact_mod_cast hU]
  have hvol : (2*(H:ℝ)+1)^2*(2*(U:ℝ)+1) + (2*(H:ℝ)+1)^4 ≤
      81 * ((H:ℝ)^2*U + (H:ℝ)^4) := by
    refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) hx 2) hy
        (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hx 4)).trans ?_
    linarith only [show (0:ℝ) ≤ (H:ℝ)^2*U by positivity]
  exact ((hbox R H U hR P S hp).trans
    (mul_le_mul_of_nonneg_left hvol (by positivity))).trans_eq (by ring)

/-- In the thin regime H² ≤ U, one volume term suffices. -/
theorem box_moment_thin {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H U : ℕ, H < R → 1 ≤ H → H^2 ≤ U →
      ∀ (P : Finset Block) (S : Finset ℕ), P ⊆ box R H U →
      (∑ D ∈ S, (mult P D : ℝ)^2) ≤ C * (R:ℝ)^ε * ((H:ℝ)^2 * U) := by
  obtain ⟨C,hC,hbox⟩ := box_moment_scale hε
  refine ⟨2*C,by positivity,?_⟩
  intro R H U hR hH hU P S hp
  have h1 : 1 ≤ U := (one_le_pow₀ hH).trans hU
  have h2 : (H:ℝ)^2 ≤ U := by exact_mod_cast hU
  have hv : (H:ℝ)^2 * U + (H:ℝ)^4 ≤ 2*((H:ℝ)^2 * U) := by
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (H:ℝ))]
  exact ((hbox R H U hR hH h1 P S hp).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq (by ring)

end GrossCrossings.Directional.PartnerDivisor
