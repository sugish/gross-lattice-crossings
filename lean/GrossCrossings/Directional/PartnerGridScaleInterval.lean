import GrossCrossings.Directional.PartnerIncidence
import GrossCrossings.Directional.BlockUnitMobius
import GrossCrossings.Directional.BlockUnitInterval
import GrossCrossings.Directional.PartnerScaleUnit

/-!
# Coprime numerators in a long sharp window

The count includes all signed integer representatives. Negation exchanges
the half-open interval with the convention in the progression estimate.
-/

namespace GrossCrossings.Directional.PartnerGridScale

open PartnerIncidence Finset ArithmeticFunction BlockUnit
open scoped ArithmeticFunction.Moebius

private theorem multiples (L U : ℝ) (d : ℕ) :
    ((Ico ⌈L⌉ ⌈U⌉).filter fun n : ℤ => (d:ℤ) ∣ n).card =
    (progression (-U) (-L) d 0).card := by
  have he (n : ℤ) :
      n ∈ (Ico ⌈L⌉ ⌈U⌉).filter (fun n : ℤ => (d:ℤ) ∣ n) ↔
      -n ∈ progression (-U) (-L) d 0 := by
    rw [mem_filter, mem_Ico, Int.ceil_le, Int.lt_ceil, mem_progression, Int.cast_neg,
      neg_lt_neg_iff, neg_le_neg_iff, Int.modEq_iff_dvd, sub_neg_eq_add, zero_add]
    exact and_congr and_comm Iff.rfl
  apply card_bij (fun n _ => -n) (fun n hn => (he n).mp hn)
  · intro n _ m _ h
    exact neg_injective h
  · intro n hn
    exact ⟨-n, (he _).mpr (by simpa using hn), neg_neg n⟩

private theorem interval_error {L U : ℝ} (hl : L ≤ U) {E : ℕ} (hE : 0 < E) :
    |(((Ico ⌈L⌉ ⌈U⌉).filter (fun n : ℤ => Int.gcd n E = 1)).card:ℝ)
      - (U-L) * ((E.totient:ℝ)/E)| ≤ (E.divisors.card:ℝ) := by
  have hi (n : ℤ) : (if Int.gcd n E = 1 then (1:ℝ) else 0) =
      ∑ d ∈ E.divisors, if (d : ℤ) ∣ n then (μ d:ℝ) else 0 := by
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm (E : ℤ) n]
      using unit_indicator hE.ne' n
  have hh : (((Ico ⌈L⌉ ⌈U⌉).filter (fun n : ℤ => Int.gcd n E = 1)).card:ℝ) =
      ∑ d ∈ E.divisors, (μ d:ℝ) * (progression (-U) (-L) d 0).card := by
    calc
      _ = ∑ n ∈ Ico ⌈L⌉ ⌈U⌉, if Int.gcd n E = 1 then (1:ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by
        simp_rw [hi]
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [← sum_filter, sum_const, nsmul_eq_mul, multiples, mul_comm]
  rw [hh, ← totient_ratio hE.ne', mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ E.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd' : (0:ℤ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have ht := progression_error (neg_le_neg hl) hd' 0
      have hm : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      rw [show (U-L)*((μ d:ℝ)/d) = (μ d:ℝ)*((-L - -U)/((d:ℤ):ℝ)) by push_cast; ring,
        ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (by rwa [one_mul])
    _ = _ := by simp

/-- One target determinant. The absolute error is at most its divisor count. -/
theorem numerators_error {a b X : ℝ} {D E : ℕ} (j : ℕ)
    (hab : a ≤ b) (hx : 0 ≤ X) (he : 0 < E) :
    |((numerators a b X D E j).card:ℝ) - (b-a)*X/D * ((E.totient:ℝ)/E)| ≤
      (E.divisors.card:ℝ) := by
  have hl : ((E:ℝ)*j-b*X)/D ≤ ((E:ℝ)*j-a*X)/D :=
    div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hab hx) _) (Nat.cast_nonneg D)
  have h := interval_error hl he
  rw [show ((E:ℝ)*j-a*X)/D - ((E:ℝ)*j-b*X)/D = (b-a)*X/D by ring] at h
  exact h

/-- A direct divisor-count lower bound for the totient ratio. -/
theorem divisor_totient {E : ℕ} (he : 0 < E) :
    1 ≤ (E.divisors.card:ℝ) * ((E.totient:ℝ)/E) := by
  have hs : insert 1 E.primeFactors ⊆ E.divisors := by
    intro p hp
    rw [Nat.mem_divisors]
    rcases mem_insert.mp hp with h | h
    · exact ⟨h.symm ▸ one_dvd E, he.ne'⟩
    · exact ⟨Nat.dvd_of_mem_primeFactors h,he.ne'⟩
  have ht := card_le_card hs
  rw [card_insert_of_notMem (fun h => Nat.not_prime_one (Nat.prime_of_mem_primeFactors h))] at ht
  have h := PartnerScale.totient_bound E 1 fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [one_mul, add_comm 1] at h
  have h' : E ≤ E.divisors.card * E.totient := h.trans (Nat.mul_le_mul_right E.totient ht)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < E),one_mul]
  exact_mod_cast h'

end GrossCrossings.Directional.PartnerGridScale
