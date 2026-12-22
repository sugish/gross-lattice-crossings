import GrossCrossings.Directional.CrossDilates
import GrossCrossings.Directional.SignFiberJordan
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt

/-!
# A vertical test on primitive points

A predicate on the second coordinate is tested on every divisor subgrid.
Möbius inversion and a finite count of divisors give a uniform bound for
the discrepancy. The hypothesis on the predicate is independent of how
it is represented as a circle arc.
-/

namespace GrossCrossings.Directional.SignFiberMobius

open Finset ArithmeticFunction SignFiberJordan

variable {N d : ℕ}

private theorem subgrid_sum (hN : 0 < N) (hd : d ∣ N) (f : ℕ → ℝ) :
    CrossDilates.column (range N ×ˢ range N) (fun x => Nat.gcd x.1 x.2) (fun x => f x.2) d =
      ((N / d : ℕ) : ℝ) * ∑ b ∈ range (N / d), f (d * b) := by
  have hp := Nat.pos_of_dvd_of_pos hd hN
  have step {a : ℕ} : d * a < N ↔ a < N / d := by
    conv_rhs => rw [← Nat.mul_lt_mul_left hp, Nat.mul_div_cancel' hd]
  rw [CrossDilates.column, ← sum_filter]
  have h : (∑ x ∈ range (N / d) ×ˢ range (N / d), f (d * x.2)) =
      ((N / d : ℕ) : ℝ) * ∑ b ∈ range (N / d), f (d * b) := by
    rw [sum_product]
    simp
  rw [← h]
  symm
  refine sum_bij (fun x _ => (d * x.1, d * x.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [mem_product, mem_range] at hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (step.mpr hx.1),
        mem_range.mpr (step.mpr hx.2)⟩, Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)⟩
  · intro x _ y _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd he))
  · rintro ⟨a,b⟩ hx
    simp only [mem_filter, mem_product, mem_range, Nat.dvd_gcd_iff] at hx
    obtain ⟨⟨ha,hb⟩, ⟨c,rfl⟩, ⟨e,rfl⟩⟩ := hx
    exact ⟨(c,e), mem_product.mpr ⟨mem_range.mpr (step.mp ha), mem_range.mpr (step.mp hb)⟩,
      rfl⟩

/-- The exact inversion formula, allowing an arbitrary vertical weight. -/
theorem vertical_sum (hN : 0 < N) (f : ℕ → ℝ) :
    (∑ x ∈ primitivePairs N, f x.2) =
      ∑ d ∈ N.divisors, (moebius d : ℝ) *
        (((N / d : ℕ) : ℝ) * ∑ b ∈ range (N / d), f (d * b)) := by
  have he : (∑ x ∈ primitivePairs N, f x.2) =
      CrossDilates.partners (range N ×ˢ range N) (fun x => Nat.gcd x.1 x.2)
        (fun x => f x.2) N := by
    rw [primitivePairs, sum_filter, CrossDilates.partners]
    simp only [Nat.Coprime, Nat.gcd_assoc]
  rw [he, CrossDilates.expand_coprime _ _ _ hN]
  exact sum_congr rfl fun d hd =>
    congrArg ((moebius d : ℝ) * ·) (subgrid_sum hN (Nat.dvd_of_mem_divisors hd) f)

private theorem centered_count {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (v : ℝ) : (∑ x ∈ s, ((if P x then (1 : ℝ) else 0) - v)) =
      ((s.filter P).card : ℝ) - (s.card : ℝ) * v := by
  rw [sum_sub_distrib, ← sum_filter]
  simp

/-- The unnormalized counting error is at most N times the divisor count. -/
theorem vertical_error (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P] {v : ℝ}
    (hgrid : ∀ d ∈ N.divisors, |(((range (N / d)).filter fun b => P (d * b)).card : ℝ) -
      ((N / d : ℕ) : ℝ) * v| ≤ 1) :
    |(((primitivePairs N).filter fun x => P x.2).card : ℝ) -
      ((primitivePairs N).card : ℝ) * v| ≤ (N : ℝ) * N.divisors.card := by
  rw [← centered_count, vertical_sum hN (fun b => (if P b then (1 : ℝ) else 0) - v)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ N.divisors, (N : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul, abs_mul, Nat.abs_cast,
        centered_count (range (N / d)) (fun b => P (d * b)) v, card_range]
      have hμ : |(moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (abs_moebius_le_one (n := d))
      refine (mul_le_of_le_one_left (by positivity) hμ).trans ?_
      exact (mul_le_of_le_one_right (by positivity) (hgrid d hd)).trans
        (Nat.cast_le.mpr (Nat.div_le_self _ _))
    _ = _ := by simp [mul_comm]

/-- Pair a large divisor with the small complementary divisor. -/
theorem divisor_bound (N : ℕ) : N.divisors.card ≤ 2 * N.sqrt := by
  have hsmall : (N.divisors.filter fun d => d ≤ N.sqrt).card ≤ N.sqrt := by
    refine (card_le_card (t := Icc 1 N.sqrt) ?_).trans (by simp)
    intro d hd
    obtain ⟨hd,hds⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hds⟩
  have hlarge : (N.divisors.filter fun d => ¬ d ≤ N.sqrt).card ≤ N.sqrt := by
    refine (card_le_card_of_injOn (t := Icc 1 N.sqrt) (fun d => N / d) ?_ ?_).trans (by simp)
    · intro d hd
      obtain ⟨hd,hds⟩ := mem_filter.mp hd
      have hdv := Nat.dvd_of_mem_divisors hd
      have hN := Nat.pos_of_mem_divisors hd
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)) hdv) hN, ?_⟩
      have hsq := Nat.sqrt_lt.mp (lt_of_not_ge hds)
      have he := Nat.mul_div_cancel' hdv
      have hlt : N / d < d := (Nat.mul_lt_mul_left hN).mp (he.trans_lt hsq)
      exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_right _ hlt.le).trans_eq he)
    · intro d hd e he h
      have dh := (mem_filter.mp hd).1
      have eh := (mem_filter.mp he).1
      have dn := Nat.div_div_self (Nat.dvd_of_mem_divisors dh) (Nat.ne_zero_of_mem_divisors dh)
      have en := Nat.div_div_self (Nat.dvd_of_mem_divisors eh) (Nat.ne_zero_of_mem_divisors eh)
      exact dn.symm.trans ((congrArg (N / ·) h).trans en)
  rw [two_mul]
  exact (card_filter_add_card_filter_not (s := N.divisors) (fun d => d ≤ N.sqrt)).symm.le.trans
    (Nat.add_le_add hsmall hlarge)

theorem vertical_error_sqrt (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P] {v : ℝ}
    (hgrid : ∀ d ∈ N.divisors, |(((range (N / d)).filter fun b => P (d * b)).card : ℝ) -
      ((N / d : ℕ) : ℝ) * v| ≤ 1) :
    |(((primitivePairs N).filter fun x => P x.2).card : ℝ) -
      ((primitivePairs N).card : ℝ) * v| ≤ 2 * N * Real.sqrt N := by
  have hs : (N.sqrt : ℝ) ≤ Real.sqrt N :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
  have hd : (N.divisors.card : ℝ) ≤ 2 * (N.sqrt : ℝ) := by exact_mod_cast divisor_bound N
  refine (vertical_error hN P hgrid).trans ?_
  rw [mul_comm (2 : ℝ) (N : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
    (by positivity)

private theorem full_product (N : ℕ) (hN : 0 < N) :
    ∏ i ∈ Icc 2 N, (1 - 1 / (i : ℝ) ^ 2) = ((N : ℝ) + 1) / (2 * N) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    · have hp := Nat.pos_of_ne_zero hn
      rw [prod_Icc_succ_top (by omega), ih hp, Nat.cast_succ]
      field_simp
      ring

/-- The product over every integer from 2 to N gives a lower bound for
the product over the prime divisors, hence at least half the square survives. -/
theorem primitive_half (hN : 0 < N) :
    (N : ℝ) ^ 2 / 2 ≤ ((primitivePairs N).card : ℝ) := by
  have hsub : N.primeFactors ⊆ Icc 2 N :=
    fun i hi => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hi).two_le,
      Nat.le_of_mem_primeFactors hi⟩
  have hprod : ∏ i ∈ Icc 2 N, (1 - 1 / (i : ℝ) ^ 2) ≤
      ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    apply prod_le_prod_of_subset_of_le_one hsub
    · intro i hi
      have h : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from le_trans
        (by decide : 1 ≤ 2) (mem_Icc.mp hi).1)
      exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ h))
    · intro i _ _
      exact sub_le_self _ (by positivity)
  rw [full_product N hN] at hprod
  have hhalf : (1 : ℝ) / 2 ≤ ((N : ℝ) + 1) / (2 * N) := by
    field_simp
    linarith
  rw [card_primitivePairs hN, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hhalf.trans hprod) (sq_nonneg _)

/-- Discrepancy for a uniform primitive pair, including N = 1. -/
theorem vertical_probability (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P] {v : ℝ}
    (hgrid : ∀ d ∈ N.divisors, |(((range (N / d)).filter fun b => P (d * b)).card : ℝ) -
      ((N / d : ℕ) : ℝ) * v| ≤ 1) :
    |(((primitivePairs N).filter fun x => P x.2).card : ℝ) /
      ((primitivePairs N).card : ℝ) - v| ≤ 4 / Real.sqrt N := by
  have hJ : 0 < ((primitivePairs N).card : ℝ) := Nat.cast_pos.mpr (SignFiberJordan.card_pos hN)
  rw [div_sub' hJ.ne', abs_div, abs_of_pos hJ, div_le_iff₀ hJ]
  refine (vertical_error_sqrt hN P hgrid).trans ?_
  calc
    _ = (4 / Real.sqrt N) * ((N : ℝ) ^ 2 / 2) := by
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (primitive_half hN) (by positivity)

end GrossCrossings.Directional.SignFiberMobius
