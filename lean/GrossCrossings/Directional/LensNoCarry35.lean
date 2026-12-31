import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Central binomial coefficients with no carries

A digit at most half the maximal digit can be doubled without changing
the quotient at the next step. Each application of Lucas's theorem
then removes a factor that is prime to the base.
-/

namespace GrossCrossings.Directional.LensNoCarry35

/-- No carry anywhere in the base-`p` doubling implies nondivisibility. -/
theorem not_dvd_choose {p q : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : ∀ i : ℕ, (q / p ^ i) % p ≤ (p - 1) / 2) :
    ¬p ∣ (2 * q).choose q := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : 2 < p := by
    obtain ⟨k, hk⟩ := ho
    have := hp.two_le
    omega
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hz : q = 0
    · subst q
      simpa only [Nat.mul_zero, Nat.choose_zero_right] using hp.not_dvd_one
    have hlow : 2 * (q % p) < p := by
      have h0 := hd 0
      rw [pow_zero, Nat.div_one] at h0
      omega
    have hmod : (2 * q) % p = 2 * (q % p) := by
      rw [Nat.mul_mod, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt hlow]
    have hdiv : 2 * q / p = 2 * (q / p) := by
      have hsplit : 2 * q = 2 * (q % p) + p * (2 * (q / p)) := by
        rw [Nat.mul_left_comm p 2, ← Nat.mul_add, Nat.mod_add_div]
      rw [hsplit, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hlow, Nat.zero_add]
    have hfirst : ¬p ∣ (2 * (q % p)).choose (q % p) := by
      intro h
      have hf : p ∣ (2 * (q % p)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (show q % p ≤ 2 * (q % p) by omega),
          Nat.mul_assoc]
        exact dvd_mul_of_dvd_left h _
      exact hlow.not_ge (hp.dvd_factorial.mp hf)
    have hnext : ¬p ∣ (2 * (q / p)).choose (q / p) := by
      apply ih (q / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp.one_lt)
      intro i
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact hd (i + 1)
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := 2 * q) (k := q)
    rw [hmod, hdiv] at hlucas
    intro h
    exact (hp.dvd_mul.mp ((hlucas.dvd_iff dvd_rfl).mp h)).elim hfirst hnext

#print axioms not_dvd_choose

end GrossCrossings.Directional.LensNoCarry35
