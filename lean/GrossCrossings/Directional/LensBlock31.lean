import Mathlib.Data.Nat.Choose.Factorization

/-!
# Carries with independent shifts by whole prime-power blocks

The two shifted inputs lie below a common multiple of the block size.
Their deficits control the low digits of the original inputs, even when
the original binomial coefficient has arbitrarily many higher digits.
-/

namespace GrossCrossings.Directional.LensBlock31

/-- Both the upper endpoint and the shift are multiples of the modulus. -/
private theorem residue_deficit {m Q u x : ℕ} (hQ : m ∣ Q) (hu : m ∣ u)
    (hx : x + u < Q) : m ≤ x % m + (Q - u - x) := by
  have hlt : x < Q - u := by omega
  apply Nat.le_of_dvd (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_sub_of_le hlt.le,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hQ hu)]

/-- Kummer's theorem detects a carry in the unshifted sum at every power
of p strictly above j and at most the block size. -/
theorem carry_dvd {p d j k l x y M : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjQ : j < p ^ d) (hx : x + k * p ^ d < M * p ^ d)
    (hy : y + l * p ^ d < M * p ^ d)
    (he : (x + k * p ^ d) + (y + l * p ^ d) + j + 1 = 2 * (M * p ^ d)) :
    p ^ (d - Nat.log p j) ∣ (x + y).choose x := by
  have hlog : Nat.log p j < d := Nat.log_lt_of_lt_pow hj.ne' hjQ
  have htop : Nat.log p (x + y) < Nat.log p (x + y) + d + 1 := by omega
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos (Nat.le_add_right x y)).ne',
    Nat.factorization_choose hp (Nat.le_add_right x y) htop, Nat.add_sub_cancel_left]
  refine le_trans (b := (Finset.Ico (Nat.log p j + 1) (d + 1)).card) ?_
    (Finset.card_le_card ?_)
  · rw [Nat.card_Ico]
    omega
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have hjm : j < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt hi₁
  have hm : p ^ i ∣ p ^ d := pow_dvd_pow p (by omega)
  have hmul (a : ℕ) : p ^ i ∣ a * p ^ d := dvd_mul_of_dvd_right hm a
  have h₁ := residue_deficit (hmul M) (hmul k) hx
  have h₂ := residue_deficit (hmul M) (hmul l) hy
  omega

#print axioms carry_dvd

end GrossCrossings.Directional.LensBlock31
