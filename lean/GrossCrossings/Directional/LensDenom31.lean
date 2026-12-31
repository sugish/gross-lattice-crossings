import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The sharp weight bound on binomial coefficients of prime-power order

For the coefficient of degree `i` in `((1+T)^(p^e)-1)/T`, its valuation
defect relative to the constant coefficient is exactly `v_p(i+1)`.
For every prime, the weight `(p-1) v_p(i+1)` is at most `i`, with equality
only in degrees `0` and `p-1`.
-/

namespace GrossCrossings.Directional.LensDenom31

/-- The coefficient valuation and its defect add to the exponent of the order. -/
theorem choose_val_add {p e i : ℕ} [hp : Fact p.Prime] (hi : i < p ^ e) :
    padicValNat p ((p ^ e).choose (i + 1)) + padicValNat p (i + 1) = e := by
  rw [← Nat.factorization_def _ hp.out, ← Nat.factorization_def _ hp.out]
  exact Nat.factorization_choose_prime_pow_add_factorization hp.out hi (Nat.succ_ne_zero i)

private theorem linear_pow (p k : ℕ) (hp : 1 < p) :
    (p - 1) * k + 1 ≤ p ^ k ∧ ((p - 1) * k + 1 = p ^ k → k ≤ 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      rw [Nat.mul_one, pow_one]
      omega
    have hpos : 0 < (p - 1) * k := Nat.mul_pos (by omega) (by omega)
    have hmul := Nat.mul_lt_mul_of_pos_left hp hpos
    rw [Nat.mul_one] at hmul
    have hs : (p - 1) * (k + 1) + 1 < p ^ (k + 1) := by
      rw [Nat.mul_succ, pow_succ]
      calc
        _ = (p - 1) * k + p := by omega
        _ < (p - 1) * k * p + p := by omega
        _ = ((p - 1) * k + 1) * p := (Nat.succ_mul _ _).symm
        _ ≤ p ^ k * p := Nat.mul_le_mul_right _ ih.1
    exact ⟨hs.le, fun he => (hs.ne he).elim⟩

/-- The defect costs at least `p-1` degrees per valuation step. -/
theorem weighted_val_le (p i : ℕ) [hp : Fact p.Prime] :
    (p - 1) * padicValNat p (i + 1) ≤ i := by
  have hpow : p ^ padicValNat p (i + 1) ≤ i + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
  exact Nat.le_of_succ_le_succ ((linear_pow p _ hp.out.one_lt).1.trans hpow)

/-- The two equality cases, valid also at the prime two. -/
theorem weighted_val_eq_iff (p i : ℕ) [hp : Fact p.Prime] :
    (p - 1) * padicValNat p (i + 1) = i ↔ i = 0 ∨ i = p - 1 := by
  constructor
  · intro he
    have hpow : p ^ padicValNat p (i + 1) ≤ i + 1 :=
      Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
    obtain ⟨hle, hstrict⟩ := linear_pow p (padicValNat p (i + 1)) hp.out.one_lt
    have hk := hstrict (le_antisymm hle (by omega))
    rcases show padicValNat p (i + 1) = 0 ∨ padicValNat p (i + 1) = 1 by omega with hz | ho
    · rw [hz, mul_zero] at he
      exact Or.inl he.symm
    · rw [ho, mul_one] at he
      exact Or.inr he.symm
  · rintro (rfl | rfl)
    · rw [zero_add, padicValNat_one_right, mul_zero]
    · rw [Nat.sub_add_cancel hp.out.one_lt.le, padicValNat_self, mul_one]

/-- A coefficient-level form for use with products in a reciprocal series. -/
theorem choose_weight {p e i : ℕ} [Fact p.Prime] (hi : i < p ^ e) :
    (p - 1) * e ≤ i + (p - 1) * padicValNat p ((p ^ e).choose (i + 1)) ∧
    ((p - 1) * e = i + (p - 1) * padicValNat p ((p ^ e).choose (i + 1)) ↔
      i = 0 ∨ i = p - 1) := by
  have hsum := congrArg (fun n => (p - 1) * n) (choose_val_add hi)
  rw [mul_add] at hsum
  have hle := weighted_val_le p i
  rw [← weighted_val_eq_iff p i]
  omega

end GrossCrossings.Directional.LensDenom31
