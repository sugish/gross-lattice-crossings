import GrossCrossings.Directional.LensSylowShift39
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Total first shift for a prime-power order

The geometric expansion of a shift over the first p^t indices counts the
successive divisibility conditions on m + 1. Each layer has the same
total contribution over this range.
-/

namespace GrossCrossings.Directional.LensSylow39

open Finset

variable {p a t m : ℕ}

/-- Expand the prime-power shift in layers indexed by the exponent a + i. -/
theorem firstShift_prime_pow_expansion (hp : p.Prime) (ha : 0 < a) (hm : m < p ^ t) :
    firstShift (one_lt_pow₀ hp.one_lt ha.ne') m =
      1 + ∑ i ∈ range (t - a + 1), if p ^ (a + i) ∣ m + 1 then p ^ i * (p - 1) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p (m + 1) ≤ t :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp
      ((Nat.le_of_dvd (Nat.succ_pos m) pow_padicValNat_dvd).trans hm)
  have hf : (range (t - a + 1)).filter (fun i => p ^ (a + i) ∣ m + 1) =
      range (padicValNat p (m + 1) + 1 - a) := by
    ext i
    rw [mem_filter, mem_range, mem_range, padicValNat_dvd_iff_le (show m + 1 ≠ 0 by omega)]
    omega
  rw [(firstShift_spec (one_lt_pow₀ hp.one_lt ha.ne') m).unique (least_prime_power hp ha m),
    ← sum_filter, hf, ← sum_mul, Nat.add_comm 1]
  symm
  simpa only [Nat.sub_add_cancel hp.one_lt.le] using
    geom_sum_mul_add (p - 1) (padicValNat p (m + 1) + 1 - a)

private theorem layer_sum (hp : p.Prime) (hat : a ≤ t) (i : ℕ)
    (hi : i ∈ range (t - a + 1)) :
    (∑ m ∈ range (p ^ t), if p ^ (a + i) ∣ m + 1 then p ^ i * (p - 1) else 0) =
      (p - 1) * p ^ (t - a) := by
  rw [mem_range] at hi
  have hq : p ^ t / p ^ (a + i) = p ^ (t - (a + i)) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
    rw [← pow_add]
    congr 1
    omega
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.card_multiples, hq, ← mul_assoc,
    ← pow_add, show t - (a + i) + i = t - a by omega, Nat.mul_comm]

theorem sum_firstShift_prime_pow (hp : p.Prime) (ha : 0 < a) (hat : a ≤ t) :
    (∑ m ∈ range (p ^ t), firstShift (one_lt_pow₀ hp.one_lt ha.ne') m) =
      p ^ t + (p - 1) * p ^ (t - a) * (t - a + 1) := by
  rw [sum_congr rfl (fun m hm => firstShift_prime_pow_expansion hp ha (mem_range.mp hm)),
    sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_comm,
    sum_congr rfl (layer_sum hp hat), sum_const, card_range, smul_eq_mul,
    Nat.mul_comm (t - a + 1)]

#print axioms firstShift_prime_pow_expansion
#print axioms sum_firstShift_prime_pow

end GrossCrossings.Directional.LensSylow39
