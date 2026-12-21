import GrossCrossings.Directional.FrobeniusParts
import GrossCrossings.Directional.FrobeniusPrimeBand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From prime bands to the largest common prime and the sum of large hits

Use the finite set of prime divisors of q. A band [exp y, exp (2y))
and the remaining tail are disjoint, including the upper endpoint.
All probabilities use the full residue system, including zero.
-/

open Finset GrossCrossings.Directional.FrobeniusPrimeBand

namespace GrossCrossings.Directional.FrobeniusLargePrime

noncomputable section

variable {q r : ℕ} {A y u : ℝ}

/-- A uniform bound on the weighted reciprocal mass of a prime band. -/
def BandBound (q r : ℕ) (A : ℝ) : Prop :=
  ∀ y : ℝ, 1 ≤ y →
    y^r * (∑ p ∈ band q (Real.exp y), (1 : ℝ) / p) ≤ A^r

/-- The upper tail includes primes at the threshold. -/
def upper (q : ℕ) (y : ℝ) : Finset ℕ :=
  q.primeFactors.filter fun p => y ≤ Real.log p

private theorem mass_split (q : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ upper q y, (1 : ℝ) / p) =
    (∑ p ∈ band q (Real.exp y), (1 : ℝ) / p) +
      ∑ p ∈ upper q (2*y), (1 : ℝ) / p := by
  have hb (p : ℕ) (hp : p ∈ q.primeFactors) :
      p ∈ band q (Real.exp y) ↔ y ≤ Real.log p ∧ Real.log p < 2*y := by
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)
    have he : Real.exp (2*y) = (Real.exp y)^2 := by
      rw [two_mul, Real.exp_add, pow_two]
    rw [band, mem_filter, Real.le_log_iff_exp_le hp', Real.log_lt_iff_lt_exp hp', he]
    exact and_iff_right hp
  have he : upper q y = band q (Real.exp y) ∪ upper q (2*y) := by
    ext p
    by_cases hp : p ∈ q.primeFactors
    · rw [mem_union, hb p hp]
      simp only [upper, mem_filter, hp, true_and]
      constructor
      · intro h
        exact (lt_or_ge (Real.log p) (2*y)).imp_left fun h' => ⟨h, h'⟩
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    · simp only [upper, band, mem_union, mem_filter, hp, false_and, or_self]
  have hd : Disjoint (band q (Real.exp y)) (upper q (2*y)) := by
    apply disjoint_left.mpr
    intro p h1 h2
    obtain ⟨hp, hl⟩ := mem_filter.mp h2
    exact (hb p hp |>.mp h1).2.not_ge hl
  rw [he, sum_union hd]

/-- Sum all remaining dyadic bands by finite induction. The spare
integer n bounds how far the largest logarithm can lie beyond y. -/
private theorem tail_mass_aux (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A)
    (n : ℕ) (hy : 1 ≤ y) (hn : ∀ p ∈ q.primeFactors, Real.log p < n + y) :
    y^r * (∑ p ∈ upper q y, (1 : ℝ) / p) ≤ 2 * A^r := by
  induction n generalizing y with
  | zero =>
    have he : upper q y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      have h := hn p h1
      rw [Nat.cast_zero, zero_add] at h
      exact h.not_ge h2
    rw [he, sum_empty, mul_zero]
    positivity
  | succ n ih =>
    have hrec := ih (y := 2*y) (by linarith) (by
      intro p hp
      have h := hn p hp
      rw [Nat.cast_succ] at h
      linarith)
    rw [mul_pow, mul_assoc] at hrec
    have h2 : (2 : ℝ) ≤ 2^r := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    have hs : 0 ≤ y^r * (∑ p ∈ upper q (2*y), (1 : ℝ) / p) :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hh := (mul_le_mul_of_nonneg_right h2 hs).trans hrec
    rw [mass_split q hy, mul_add]
    linarith only [hh, hB y hy]

/-- Weighted reciprocal mass above any logarithmic threshold. -/
theorem tail_mass (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A) (hy : 1 ≤ y) :
    y^r * (∑ p ∈ upper q y, (1 : ℝ) / p) ≤ 2 * A^r := by
  apply tail_mass_aux hr hA hB q hy
  intro p hp
  have hq : 0 < q := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have hpq : (p : ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp))
  linarith [Real.log_le_self (Nat.cast_nonneg p)]

/-- Multiples of the squarefree product indexed by S. -/
private def multiples (q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range q).filter fun t => (∏ p ∈ S, p) ∣ t

private def cover (q : ℕ) (S P : Finset ℕ) : Finset ℕ :=
  P.biUnion fun p => multiples q (insert p S)

private theorem prime_prod_dvd {S : Finset ℕ} (hS : S ⊆ q.primeFactors) :
    (∏ p ∈ S, p) ∣ q :=
  (prod_dvd_prod_of_subset _ _ (fun p => p) hS).trans (Nat.prod_primeFactors_dvd q)

private theorem cover_bound (hq : 0 < q) {S P : Finset ℕ}
    (hS : S ⊆ q.primeFactors) (hP : P ⊆ q.primeFactors) (hd : ∀ p ∈ P, p ∉ S) :
    ((cover q S P).card : ℝ) ≤
      q * (∏ p ∈ S, (1 : ℝ) / p) * ∑ p ∈ P, (1 : ℝ) / p := by
  rw [cover, mul_sum]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro p hp
  have he := prime_prod_dvd (insert_subset (hP hp) hS)
  have hm : (0 : ℝ) < (∏ r ∈ insert p S, r : ℕ) :=
    Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos he hq)
  have hc : ((q / (∏ r ∈ insert p S, r) : ℕ) : ℝ) = q / (∏ r ∈ insert p S, r : ℕ) := by
    apply (eq_div_iff hm.ne').mpr
    exact_mod_cast Nat.div_mul_cancel he
  rw [multiples, card_hits he, hc, Nat.cast_prod, prod_insert (hd p hp),
    prod_div_distrib, prod_const_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  exact le_of_eq (by ring)

/-- Residues with at least one large prime common to q and t. -/
def largeHit (q : ℕ) (y : ℝ) : Finset ℕ :=
  (range q).filter fun t => ∃ p ∈ upper q y, p ∣ t

theorem mem_largeHit_iff {t : ℕ} (hq : 0 < q) :
    t ∈ largeHit q y ↔
      t < q ∧ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.gcd q t ∧ y ≤ Real.log p := by
  rw [largeHit, mem_filter, mem_range]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p, hp, hpt⟩
    obtain ⟨hpq, hpy⟩ := mem_filter.mp hp
    exact ⟨p, Nat.prime_of_mem_primeFactors hpq,
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpq) hpt, hpy⟩
  · rintro ⟨p, hp, hd, hy⟩
    exact ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (Nat.gcd_dvd_left q t), hq.ne'⟩, hy⟩, hd.trans (Nat.gcd_dvd_right q t)⟩

/-- Weak upper bound for the log of the largest common prime. -/
theorem largeHit_tail (hq : 0 < q) (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A)
    (hy : 1 ≤ y) :
    y^r * ((largeHit q y).card / (q : ℝ)) ≤ 2 * A^r := by
  have he : largeHit q y ⊆ cover q ∅ (upper q y) := by
    intro t ht
    obtain ⟨htq, p, hp, hpt⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨htq, by simpa using hpt⟩⟩
  have hc := (Nat.cast_le.mpr (card_le_card he)).trans
    (cover_bound hq (empty_subset _) (filter_subset _ _) (by simp))
  rw [prod_empty, mul_one, mul_comm] at hc
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr hc)
    (by positivity)).trans (tail_mass hr hA hB hy)

private def big (q : ℕ) (A : ℝ) : Finset ℕ :=
  q.primeFactors.filter fun p => A < Real.log p

private def hits (q : ℕ) (A : ℝ) (t : ℕ) : Finset ℕ :=
  (big q A).filter fun p => p ∣ t

private theorem X3_sum (q : ℕ) (A : ℝ) (t : ℕ) :
    FrobeniusParts.X3 q A t = ∑ p ∈ hits q A t, Real.log p := by
  rw [FrobeniusParts.X3, hits, big, filter_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [and_comm]

private theorem hits_prod_dvd (q : ℕ) (A : ℝ) (t : ℕ) :
    (∏ p ∈ hits q A t, p) ∣ t := by
  by_cases ht : t = 0
  · rw [ht]
    exact dvd_zero _
  apply prime_prod_dvd
  intro p hp
  obtain ⟨hb, hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hb).1, hd, ht⟩

/-- After retaining the other hits S, the largest hit must satisfy this threshold. -/
private def candidates (q : ℕ) (A u : ℝ) (S : Finset ℕ) : Finset ℕ :=
  (big q A).filter fun p => p ∉ S ∧ u ≤ (S.card + (1 : ℝ)) * Real.log p

private theorem X3_cover (q : ℕ) (A : ℝ) (hu : 0 < u) :
    ((range q).filter fun t => u ≤ FrobeniusParts.X3 q A t) ⊆
      (big q A).powerset.biUnion (fun S => cover q S (candidates q A u S)) := by
  intro t ht
  obtain ⟨htq, htX⟩ := mem_filter.mp ht
  rw [X3_sum] at htX
  have hn : (hits q A t).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at htX
    exact hu.not_ge htX
  obtain ⟨p, hp, hmax⟩ := exists_max_image (hits q A t) (fun p => Real.log p) hn
  let S := (hits q A t).erase p
  have hS : S ⊆ big q A := (erase_subset p _).trans (filter_subset _ _)
  refine mem_biUnion.mpr ⟨S, mem_powerset.mpr hS, mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
  · refine mem_filter.mpr ⟨(mem_filter.mp hp).1, notMem_erase _ _, ?_⟩
    have he : (S.card : ℝ) + 1 = (hits q A t).card := by
      exact_mod_cast card_erase_add_one hp
    rw [he]
    exact htX.trans (by simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmax)
  · rw [show insert p S = hits q A t from insert_erase hp]
    exact mem_filter.mpr ⟨htq, hits_prod_dvd q A t⟩

private theorem candidate_bound (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A)
    (hu : 0 < u) (S : Finset ℕ) :
    u^r * (∑ p ∈ candidates q A u S, (1 : ℝ) / p) ≤ 2 * A^r * (2^r)^S.card := by
  let Y := max A (u / (S.card + (1 : ℝ)))
  have hY : 1 ≤ Y := hA.trans (le_max_left _ _)
  have huY : u ≤ Y * (S.card + (1 : ℝ)) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hin : candidates q A u S ⊆ upper q Y := by
    intro p hp
    obtain ⟨hb, _, hl⟩ := mem_filter.mp hp
    obtain ⟨hpq, hAp⟩ := mem_filter.mp hb
    rw [mul_comm] at hl
    exact mem_filter.mpr ⟨hpq, max_le hAp.le ((div_le_iff₀ (by positivity)).mpr hl)⟩
  have hm : (S.card : ℝ) + 1 ≤ 2^S.card := by
    exact_mod_cast (show S.card + 1 ≤ 2^S.card from Nat.lt_two_pow_self)
  have hs : (∑ p ∈ candidates q A u S, (1 : ℝ) / p) ≤
      ∑ p ∈ upper q Y, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => by positivity)
  have hu2 := huY.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  calc
    _ ≤ (Y * 2^S.card)^r * (∑ p ∈ upper q Y, (1 : ℝ) / p) :=
      mul_le_mul (pow_le_pow_left₀ hu.le hu2 r) hs
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (Y^r * (∑ p ∈ upper q Y, (1 : ℝ) / p)) * (2^r)^S.card := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (tail_mass hr hA hB hY) (by positivity)

private theorem cover_weighted (hq : 0 < q) (hr : 1 ≤ r) (hA : 1 ≤ A)
    (hB : BandBound q r A) (hu : 0 < u) {S : Finset ℕ} (hS : S ⊆ big q A) :
    u^r * ((cover q S (candidates q A u S)).card : ℝ) ≤
      2 * A^r * q * ∏ p ∈ S, (2 : ℝ)^r / p := by
  have hc := cover_bound (P := candidates q A u S) hq (hS.trans (filter_subset _ _))
    ((filter_subset _ _).trans (filter_subset _ _)) (fun _ hp => (mem_filter.mp hp).2.1)
  have hrp : 0 ≤ (q : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ u^r)).trans
  rw [← mul_assoc, mul_comm (u^r), mul_assoc]
  apply (mul_le_mul_of_nonneg_left (candidate_bound hr hA hB hu S) hrp).trans
  rw [prod_div_distrib, prod_const_one, prod_div_distrib, prod_const]
  exact le_of_eq (by ring)

private theorem big_sum (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A) :
    (∑ p ∈ big q A, (1 : ℝ) / p) ≤ 2 := by
  have hin : big q A ⊆ upper q A := by
    intro p hp
    obtain ⟨hpq, hAp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpq, hAp.le⟩
  apply (sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => by positivity)).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A^r)
  rw [mul_comm (A^r) 2]
  exact tail_mass hr hA hB hA

private theorem big_product (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A) :
    (∏ p ∈ big q A, (1 + (2 : ℝ)^r / p)) ≤ Real.exp (2^(r+1)) := by
  calc
    _ ≤ ∏ p ∈ big q A, Real.exp (2^r / p) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp, pow_succ]
      have hx := mul_le_mul_of_nonneg_left (big_sum hr hA hB) (by positivity : 0 ≤ (2:ℝ)^r)
      rw [mul_sum] at hx
      simpa only [← mul_div_assoc, mul_one] using hx

/-- Weak tail for the sum of logarithms of distinct large prime hits.
For each residue, charge the largest hit after recording the set S of
other hits. Summing the resulting bounds over all S costs one finite
Euler product. No probabilistic independence hypothesis is needed. -/
theorem X3_tail (hq : 0 < q) (hr : 1 ≤ r) (hA : 1 ≤ A) (hB : BandBound q r A)
    (hu : 0 < u) :
    u^r * (((range q).filter fun t => u ≤ FrobeniusParts.X3 q A t).card / (q : ℝ)) ≤
      2 * Real.exp (2^(r+1)) * A^r := by
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hq)]
  have hc := (card_le_card (X3_cover q A hu)).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity : 0 ≤ u^r)).trans
  rw [Nat.cast_sum, mul_sum]
  calc
    _ ≤ ∑ S ∈ (big q A).powerset, (2 * A^r * q * ∏ p ∈ S, (2 : ℝ)^r / p) :=
      sum_le_sum fun _ hS => cover_weighted hq hr hA hB hu (mem_powerset.mp hS)
    _ = 2 * A^r * q * (∏ p ∈ big q A, (1 + (2 : ℝ)^r / p)) := by
      rw [← mul_sum, prod_one_add]
    _ ≤ 2 * A^r * q * Real.exp (2^(r+1)) :=
      mul_le_mul_of_nonneg_left (big_product hr hA hB) (by positivity)
    _ = _ := by ring

end

end GrossCrossings.Directional.FrobeniusLargePrime
