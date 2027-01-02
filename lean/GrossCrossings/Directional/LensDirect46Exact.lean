import GrossCrossings.Directional.LensSpecial46Binomial
import GrossCrossings.Directional.LensThreshold46

/-! # Exact valuation for an arbitrary reflected coefficient in range

A second use of the divisibility test, at an auxiliary exponent 2L+1,
bounds the excess E independently of the exponent of the given coefficient.
This avoids any sign or nonzero convention for the valuation of zero.
-/

namespace GrossCrossings.Directional.LensDirect46

open LensData46

variable {p i L A : ℕ}

/-- The excess depends only on p and i. Compare two tests on an auxiliary
row to bound it by the number of available powers of p. -/
theorem excess_le (hp : p.Prime) (hi : i+1 < p^(L+1)) : E p i ≤ L := by
  have hd : (p:ℤ)^(L+1) ∣ C p (2*L+1) i :=
    LensSpecial46.C_dvd hp hi (by omega) (by omega)
  have h := LensThreshold46.test hp (show 2*L+1 ≤ 2*L+1 by omega) hi
    (show L ≤ 2*L+1 by omega)
  by_contra! hn
  exact (h.mpr (by omega)) hd

theorem excess_log (hp : p.Prime) (i : ℕ) : E p i ≤ Nat.log p (i+1) :=
  excess_le hp (Nat.lt_pow_succ_log_self hp.one_lt _)

/-- Exact valuation, including nonvanishing as a separate assertion. -/
theorem exact_valuation (hp : p.Prime) (hA : 2*L+1 ≤ A) (hi : i+1 < p^(L+1)) :
    C p A i ≠ 0 ∧ padicValInt p (C p A i) + E p i = A := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hb := excess_le hp hi
  have he : 1 ≤ A-E p i := by omega
  have h₁ := LensThreshold46.test hp hA hi (show A-E p i ≤ A by omega)
  have h₂ := LensThreshold46.test hp hA hi (show A-E p i-1 ≤ A by omega)
  rw [padicValInt_dvd_iff] at h₁ h₂
  omega

theorem exact_at_log (hp : p.Prime) (hA : 2 * Nat.log p (i+1) + 1 ≤ A) :
    C p A i ≠ 0 ∧ padicValInt p (C p A i) + E p i = A :=
  exact_valuation hp hA (Nat.lt_pow_succ_log_self hp.one_lt _)

#print axioms excess_log
#print axioms exact_at_log

end GrossCrossings.Directional.LensDirect46
