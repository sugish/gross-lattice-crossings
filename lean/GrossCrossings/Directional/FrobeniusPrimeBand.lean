import GrossCrossings.Directional.FrobeniusWitness
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A prime band detected by the gcd tail

The multiples of two distinct primes in [x, x²) cannot overlap
below x². This gives the elementary reciprocal bound 2. On the full
residue system modulo q, the second moment then costs at most three
times the first moment.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusPrimeBand

open FrobeniusWitness

noncomputable section

def band (q : ℕ) (x : ℝ) : Finset ℕ :=
  q.primeFactors.filter fun p => x ≤ (p : ℝ) ∧ (p : ℝ) < x ^ 2

private def hit (p t : ℕ) : ℝ := if p ∣ t then 1 else 0

private theorem shifted_hits (N p : ℕ) :
    ∑ t ∈ range N, hit p (t + 1) = (↑(N / p) : ℝ) := by
  unfold hit
  rw [sum_boole, Nat.card_multiples]

/-- Shift from the interval [1,q] to the residue system [0,q).
Both endpoints have a hit when k divides q. -/
theorem card_hits {q k : ℕ} (hd : k ∣ q) :
    ((range q).filter fun t => k ∣ t).card = q / k := by
  have he := (sum_range_succ (hit k) q).symm.trans (sum_range_succ' (hit k) q)
  have he' : ∑ t ∈ range q, hit k t = ∑ t ∈ range q, hit k (t + 1) := by
    apply add_right_cancel
    rwa [show hit k 0 = hit k q by simp [hit, hd]] at he
  rw [shifted_hits] at he'
  unfold hit at he'
  rw [sum_boole] at he'
  exact_mod_cast he'

private theorem hits {q p : ℕ} (hp : 0 < p) (hd : p ∣ q) :
    ∑ t ∈ range q, hit p t = (q : ℝ) * (1 / p) := by
  unfold hit
  rw [sum_boole, card_hits hd, Nat.cast_div hd (by positivity), one_div, div_eq_mul_inv]

private theorem count_lower {N p : ℕ} (hp : 0 < p) (hle : p ≤ N) :
    (N : ℝ) * (1 / p) ≤ 2 * (↑(N / p) : ℝ) := by
  have h : N ≤ 2 * (N / p) * p := by
    have hrem := Nat.mod_lt N hp
    have hdiv := Nat.div_add_mod N p
    have hmul := Nat.mul_le_mul_left p (show 1 ≤ N / p from Nat.div_pos hle hp)
    rw [Nat.mul_one] at hmul
    rw [Nat.mul_comm _ p, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
    omega
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0 : ℝ) < p)]
  exact_mod_cast h

private theorem at_most_one {P : Finset ℕ} {x : ℝ} (hx : 0 < x)
    (hP : ∀ p ∈ P, p.Prime ∧ x ≤ (p : ℝ)) {t : ℕ} (ht : (t : ℝ) + 1 < x ^ 2) :
    ∑ p ∈ P, hit p (t + 1) ≤ 1 := by
  unfold hit
  rw [sum_boole]
  suffices h : (P.filter fun p => p ∣ t + 1).card ≤ 1 by exact_mod_cast h
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp, hpt⟩ := mem_filter.mp hp
  obtain ⟨hr, hrt⟩ := mem_filter.mp hr
  by_contra hne
  have hc := (Nat.coprime_primes (hP p hp).1 (hP r hr).1).mpr hne
  have hl := Nat.le_of_dvd (Nat.succ_pos t) (hc.mul_dvd_of_dvd_of_dvd hpt hrt)
  apply ht.not_ge
  calc
    x ^ 2 = x * x := sq x
    _ ≤ (p : ℝ) * r := mul_le_mul (hP p hp).2 (hP r hr).2 hx.le (by positivity)
    _ ≤ (t : ℝ) + 1 := by exact_mod_cast hl

/-- The bound is uniform over arbitrary finite sets of primes in [x, x²). -/
theorem reciprocal_le_two {P : Finset ℕ} {x : ℝ} (hx : 0 < x)
    (hP : ∀ p ∈ P, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < x ^ 2) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ 2 := by
  by_cases h : P.Nonempty
  · let N := P.max' h
    have hn := hP N (P.max'_mem h)
    have hpos : 0 < N := hn.1.pos
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < N)
    calc
      (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / p ≤
          2 * ∑ p ∈ P, ∑ t ∈ range N, hit p (t + 1) := by
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro p hp
        rw [shifted_hits]
        exact count_lower (hP p hp).1.pos (P.le_max' p hp)
      _ ≤ 2 * ∑ _t ∈ range N, (1 : ℝ) := by
        rw [sum_comm]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro t ht
        have htn : (t : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ht)
        exact at_most_one hx (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
          (htn.trans_lt hn.2.2)
      _ = (N : ℝ) * 2 := by simp [mul_comm]
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem joint {q p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpq : p ∣ q) (hrq : r ∣ q) :
    ∑ t ∈ range q, hit p t * hit r t ≤
      (q : ℝ) * (1 / p) * (1 / r) + (if r = p then (q : ℝ) * (1 / p) else 0) := by
  by_cases h : r = p
  · subst r
    have hdiag (t) : hit p t * hit p t = hit p t := by
      by_cases hd : p ∣ t <;> simp [hit, hd]
    simp_rw [hdiag]
    rw [hits hp.pos hpq, if_pos trivial]
    exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes hp hr).mpr (Ne.symm h)
    have hprod (t) : hit p t * hit r t = hit (p * r) t := by
      by_cases hp' : p ∣ t
      · by_cases hr' : r ∣ t
        · simp [hit, hp', hr', hc.mul_dvd_of_dvd_of_dvd hp' hr']
        · have hn : ¬ p * r ∣ t := fun he => hr' (dvd_of_mul_left_dvd he)
          simp [hit, hr', hn]
      · have hn : ¬ p * r ∣ t := fun he => hp' (dvd_of_mul_right_dvd he)
        simp [hit, hp', hn]
    simp_rw [hprod]
    rw [hits (Nat.mul_pos hp.pos hr.pos) (hc.mul_dvd_of_dvd_of_dvd hpq hrq),
      if_neg h, add_zero, Nat.cast_mul]
    simp only [one_div, mul_inv_rev, mul_assoc, mul_comm (r : ℝ)⁻¹ (p : ℝ)⁻¹, le_refl]

private theorem second_moment {q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ q) (hm : ∑ p ∈ P, (1 : ℝ) / p ≤ 2) :
    ∑ t ∈ range q, (∑ p ∈ P, hit p t) ^ 2 ≤ 3 * ((q : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
  calc
    _ = ∑ p ∈ P, ∑ r ∈ P, ∑ t ∈ range q, hit p t * hit r t := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ P, 3 * ((q : ℝ) * (1 / p)) := by
      refine sum_le_sum fun p hp => ?_
      calc
        _ ≤ ∑ r ∈ P, ((q : ℝ) * (1 / p) * (1 / r) +
            (if r = p then (q : ℝ) * (1 / p) else 0)) :=
          sum_le_sum fun r hr =>
            joint (hP p hp).1 (hP r hr).1 (hP p hp).2 (hP r hr).2
        _ ≤ 3 * ((q : ℝ) * (1 / p)) := by
          rw [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos hp]
          linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (q : ℝ) * (1 / p) by positivity)]
    _ = _ := by rw [← mul_sum, ← mul_sum]

/-- A lower bound on the gcd tail, uniform in the modulus and the band.
We count the zero residue, just as in `gcdTail`. -/
theorem reciprocal_le_gcdTail {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    ∑ p ∈ band q x, (1 : ℝ) / p ≤ 3 * gcdTail q (Real.log x) := by
  let P := band q x
  let R (t : ℕ) := ∑ p ∈ P, hit p t
  let T (t : ℕ) := Real.log x ≤ Real.log (Nat.gcd q t)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ∣ q := by
    have h := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact ⟨h.1, h.2.1⟩
  have hm : ∑ p ∈ P, (1 : ℝ) / p ≤ 2 :=
    reciprocal_le_two hx fun p hp => ⟨(hP p hp).1, (mem_filter.mp hp).2⟩
  have hfirst : ∑ t ∈ range q, R t = (q : ℝ) * ∑ p ∈ P, (1 : ℝ) / p := by
    unfold R
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun p hp => hits (hP p hp).1.pos (hP p hp).2
  have hsecond : ∑ t ∈ range q, R t ^ 2 ≤ 3 * ((q : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) :=
    second_moment hP hm
  classical
  have hpoint (t : ℕ) : 6 * R t ≤ R t ^ 2 + 9 * (if T t then 1 else 0) := by
    by_cases ht : T t
    · rw [if_pos ht]
      nlinarith [sq_nonneg (R t - 3)]
    · have hz : R t = 0 := by
        apply sum_eq_zero
        intro p hp
        apply if_neg
        intro hpt
        have hd := Nat.dvd_gcd (hP p hp).2 hpt
        have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left t hq) hd
        exact ht (Real.log_le_log hx ((mem_filter.mp hp).2.1.trans (Nat.cast_le.mpr hg)))
      rw [hz, if_neg ht]
      norm_num
  have h := sum_le_sum (s := range q) (fun t _ => hpoint t)
  rw [← mul_sum, hfirst, sum_add_distrib, ← mul_sum, sum_boole] at h
  unfold gcdTail
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < q), mul_comm]
  change (q : ℝ) * ∑ p ∈ P, (1 : ℝ) / p ≤ 3 * ((range q).filter T).card
  linarith

end

end GrossCrossings.Directional.FrobeniusPrimeBand
