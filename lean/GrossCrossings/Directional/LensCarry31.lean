import Mathlib.Data.Nat.Choose.Factorization

/-!
# Forced carries near twice a prime power

If k and l lie strictly below Q and their positive deficits sum to j+1,
then every power of p in (j,Q] records a carry in k+l.
-/

namespace GrossCrossings.Directional.LensCarry31

private theorem residue_deficit {m Q x : ℕ} (hm : m ∣ Q) (hx : x < Q) :
    m ≤ x % m + (Q - x) := by
  apply Nat.le_of_dvd (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_sub_of_le hx.le,
    Nat.mod_eq_zero_of_dvd hm]

/-- Kummer's theorem counts every exponent strictly above the base-p
logarithm of j, up to and including b. -/
theorem carry_dvd {p b j k l : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjQ : j < p ^ b) (hk : k < p ^ b) (hl : l < p ^ b)
    (he : k + l + j + 1 = 2 * p ^ b) :
    p ^ (b - Nat.log p j) ∣ (k + l).choose k := by
  have hlog : Nat.log p j < b := Nat.log_lt_of_lt_pow hj.ne' hjQ
  have htop : Nat.log p (k + l) < b + 1 := by
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
    rw [pow_succ]
    exact lt_of_lt_of_le (show k + l < p ^ b * 2 by omega)
      (Nat.mul_le_mul_left _ hp.two_le)
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos (Nat.le_add_right k l)).ne',
    Nat.factorization_choose hp (Nat.le_add_right k l) htop, Nat.add_sub_cancel_left]
  refine le_trans (b := (Finset.Ico (Nat.log p j + 1) (b + 1)).card) ?_
    (Finset.card_le_card ?_)
  · rw [Nat.card_Ico]
    omega
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi₂⟩, ?_⟩
  have hjm : j < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt hi₁
  have hm : p ^ i ∣ p ^ b := pow_dvd_pow p (by omega)
  have h₁ := residue_deficit hm hk
  have h₂ := residue_deficit hm hl
  omega

end GrossCrossings.Directional.LensCarry31
