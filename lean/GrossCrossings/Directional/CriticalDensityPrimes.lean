import GrossCrossings.Directional.CriticalDensity
import GrossCrossings.Directional.ArrivalLog
import GrossCrossings.Directional.DelaySieveMass
import Mathlib.Tactic.FieldSimp

/-!
# Choosing the two fixed cutoffs without a prime number theorem

At the odd cutoff 2n+1 the Euler product π satisfies
(2n+1)π² ≥ 1 and π log(2n+2) ≤ 3.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset
noncomputable section

def small (n : ℕ) : Finset ℕ := (Icc 3 (2*n+1)).filter Nat.Prime

theorem prime_small (n p : ℕ) (h : p ∈ small n) : Nat.Prime p := (mem_filter.mp h).2

theorem small_pos (n : ℕ) : 0 < factor (small n) := factor_pos (prime_small n)

private theorem small_succ (n : ℕ) :
    small (n+1) = if Nat.Prime (2*n+3) then insert (2*n+3) (small n) else small n := by
  have hh (p : ℕ) (hp : Nat.Prime p) (ha : 3 ≤ p) : p ≠ 2*n+2 := by
    have h : ¬2 ∣ p := fun he => by
      have := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp he
      omega
    omega
  split <;> rename_i h
  · ext p
    simp only [small,mem_filter,mem_Icc,mem_insert]
    constructor
    · rintro ⟨⟨ha,hb⟩,hp⟩
      by_cases he : p = 2*n+3
      · exact Or.inl he
      · have := hh p hp ha
        exact Or.inr ⟨⟨ha,by omega⟩,hp⟩
    · rintro (rfl | ⟨⟨ha,hb⟩,hp⟩)
      · exact ⟨by omega,h⟩
      · exact ⟨by omega,hp⟩
  · ext p
    simp only [small,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨ha,hb⟩,hp⟩
      have := hh p hp ha
      have : p ≠ 2*n+3 := fun he => h (he ▸ hp)
      exact ⟨by omega,hp⟩
    · rintro ⟨⟨ha,hb⟩,hp⟩
      exact ⟨by omega,hp⟩

theorem factor_large (n : ℕ) : 1 ≤ (2*(n : ℝ)+1) * factor (small n)^2 := by
  induction n with
  | zero => norm_num [factor,small]
  | succ n ih =>
    rw [small_succ, Nat.cast_succ]
    split
    · have hf : 2*n+3 ∉ small n := by
        intro he
        have := mem_Icc.mp (mem_filter.mp he).1
        omega
      rw [factor, prod_insert hf, Nat.cast_add, Nat.cast_mul]
      norm_num only [Nat.cast_ofNat]
      have hh := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2*(n : ℝ)+3)
      unfold factor at hh
      rw [show 2*((n : ℝ)+1)+1 = 2*n+3 by ring]
      field_simp
      have hsq := sq_nonneg (factor (small n))
      unfold factor at hsq
      nlinarith only [hh, hsq]
    · linarith only [ih,sq_nonneg (factor (small n))]

private theorem sqfree (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp := hs a (mem_insert_self ..)
    have hs' (p) (h : p ∈ s) := hs p (mem_insert_of_mem h)
    have hc : a.Coprime (∏ p ∈ s, p) := by
      rw [hp.coprime_iff_not_dvd,hp.prime.dvd_finsetProd_iff]
      rintro ⟨p,hp',hd⟩
      have he := ((hs' p hp').dvd_iff_eq hp.ne_one).mp hd
      exact ha (he.symm ▸ hp')
    rw [prod_insert ha,Nat.squarefree_mul hc]
    exact ⟨hp.squarefree,ih hs'⟩

theorem factor_small (n : ℕ) : Real.log (↑(2*n+1 : ℕ) + 1) * factor (small n) ≤ 3 := by
  let W := ∏ p ∈ small n, p
  have hw : Squarefree W := sqfree _ (prime_small n)
  have hf : W.primeFactors = small n := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hd,_⟩
      unfold W at hd
      rw [hp.prime.dvd_finsetProd_iff] at hd
      obtain ⟨q,hq,hpq⟩ := hd
      have he := ((prime_small n q hq).dvd_iff_eq hp.ne_one).mp hpq
      exact he.symm ▸ hq
    · intro h
      exact ⟨prime_small n p h, dvd_prod_of_mem _ h, hw.ne_zero⟩
  have hprod : factor (small n) = (W.totient : ℝ) / W := by
    rw [← rho_eq_totient hw.ne_zero, rho, hf]
  have hs : (Icc 1 (2*n+1)).filter (fun d => Squarefree d ∧ d.Coprime 2) ⊆ W.divisors := by
    intro d hd
    obtain ⟨hd',hc,he⟩ := mem_filter.mp hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd'
    have hdw : d.primeFactors ⊆ small n := by
      intro p hp
      have hq := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hne : p ≠ 2 := by
        rintro rfl
        exact Nat.prime_two.coprime_iff_not_dvd.mp he.symm hpd
      have := hq.two_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd h1 hpd).trans h2⟩,hq⟩
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hw.ne_zero⟩
    have hh : (∏ p ∈ d.primeFactors, p) ∣ W := prod_dvd_prod_of_subset _ _ _ hdw
    rwa [Nat.prod_primeFactors_of_squarefree hc] at hh
  have hlog : Real.log (↑(2*n+1 : ℕ) + 1) ≤ 3 * ((W : ℝ) / W.totient) := by
    rw [← sieve_divisor_mass hw]
    refine (Arrival.log_le_squarefree_sum (2*n+1)).trans (mul_le_mul_of_nonneg_left ?_
      (by norm_num))
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
    intro d hd
    have hp := (mem_Icc.mp (mem_filter.mp hd).1).1
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr hp)
      (by exact_mod_cast Nat.totient_le d)
  refine (mul_le_mul_of_nonneg_right hlog (small_pos n).le).trans ?_
  rw [hprod]
  have hw' : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne_zero
  have ht : (W.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hw.ne_zero)).ne'
  rw [mul_assoc, div_mul_div_cancel₀ ht, div_self hw', mul_one]

/-- Given a fixed width multiplier, choose a small-prime restriction
that brings the partner mean below half a count. -/
theorem choose_first (N : ℕ) (A : ℝ) :
    ∃ n ≥ N, A * factor (small n) ≤ 1/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (6*A))
  let n := max N k
  refine ⟨n,le_max_left _ _,?_⟩
  have h1 : (k : ℝ) ≤ n := by exact_mod_cast le_max_right N k
  have h2 : 6*A < Real.log (↑(2*n+1 : ℕ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    push_cast
    linarith only [hk,h1,Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right h2.le (small_pos n).le,factor_small n]

/-- The second cutoff makes the reciprocal tail negligible even
compared with the product at that cutoff. -/
theorem choose_second (N : ℕ) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n ≥ N, A / (2*(n : ℝ)+1) ≤ ε * factor (small n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((A/ε)^2)
  let n := max N k
  refine ⟨n,le_max_left _ _,?_⟩
  have h1 : (k : ℝ) ≤ n := by exact_mod_cast le_max_right N k
  have h2 := mul_le_mul_of_nonneg_left (factor_large n)
    (show (0 : ℝ) ≤ 2*n+1 by positivity)
  have h3 : (A/ε)^2 ≤ (factor (small n) * (2*(n : ℝ)+1))^2 := by
    linarith only [hk,h1,h2,Nat.cast_nonneg (α := ℝ) n]
  have h4 := le_of_sq_le_sq h3 (mul_nonneg (small_pos n).le (by positivity))
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ he] at h4
  linarith only [h4]

end
end GrossCrossings.Directional.CriticalDensity
