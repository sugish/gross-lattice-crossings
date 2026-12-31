import GrossCrossings.Directional.LensSeries31

/-!
# Largest denominator exponent in a truncated reciprocal

A reduced fraction cannot have a common prime in the numerator and
denominator. Consequently the extremal coefficient from the reciprocal
valuation theorem realizes the largest denominator exponent too.
-/

namespace GrossCrossings.Directional.LensSeriesMax31

open Finset GrossCrossings.Directional.LensSeries31

/-- The exponent in the reduced denominator is the negative part
of the valuation. The identity also holds for the rational zero. -/
theorem den_valuation (p : ℕ) [hp : Fact p.Prime] (q : ℚ) :
    padicValNat p q.den = (-padicValRat p q).toNat := by
  rw [padicValRat_def, padicValInt]
  by_cases hd : p ∣ q.den
  · have hn : ¬p ∣ q.num.natAbs := by
      intro hn
      have hg := Nat.dvd_gcd hn hd
      rw [q.reduced.gcd_eq_one] at hg
      exact hp.out.not_dvd_one hg
    rw [padicValNat.eq_zero_of_not_dvd hn]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    omega

variable {p e n : ℕ} [hp : Fact p.Prime] {c : ℕ → ℚ}

/-- Coefficientwise exponent bound and its equality at multiples of `p-1`. -/
theorem reciprocal_den_valuation (he : 0 < e) (hc : Reciprocal p e c) (i : ℕ) :
    padicValNat p (c i).den ≤ e + i / (p - 1) ∧
    ((p - 1) ∣ i → padicValNat p (c i).den = e + i / (p - 1)) := by
  rw [den_valuation]
  obtain ⟨hle, heq⟩ := reciprocal_valuation he hc i
  generalize i / (p - 1) = k at hle heq ⊢
  refine ⟨by omega, ?_⟩
  intro hd
  have hv := heq hd
  omega

/-- The last multiple of `p-1` below the truncation realizes the maximum. -/
theorem reciprocal_den_witness (he : 0 < e) (hc : Reciprocal p e c) (hn : 0 < n) :
    let j := (n - 1) / (p - 1) * (p - 1)
    j < n ∧ padicValNat p (c j).den = e + (n - 1) / (p - 1) := by
  intro j
  have hj : j ≤ n - 1 := Nat.div_mul_le_self _ _
  refine ⟨by omega, ?_⟩
  have hd : p - 1 ∣ j := dvd_mul_left _ _
  rw [(reciprocal_den_valuation he hc j).2 hd]
  unfold j
  rw [Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.out.one_lt)]

/-- The maximum is over the nonempty truncation `0 ≤ i < n`. -/
theorem reciprocal_den_max (he : 0 < e) (hc : Reciprocal p e c) (hn : 0 < n) :
    (range n).sup (fun i => padicValNat p (c i).den) = e + (n - 1) / (p - 1) := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have hin := mem_range.mp hi
    exact (reciprocal_den_valuation he hc i).1.trans
      (Nat.add_le_add_left (Nat.div_le_div_right (show i ≤ n - 1 by omega)) _)
  · obtain ⟨hj, heq⟩ := reciprocal_den_witness he hc hn
    exact heq.symm.le.trans (le_sup (f := fun i => padicValNat p (c i).den) (mem_range.mpr hj))

end GrossCrossings.Directional.LensSeriesMax31
