import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

/-! # A binomial partial fraction and its valuation

Finite differences give the identity without any use of analytic residues.
The progression starts at a positive integer. Its common difference may be
zero in the identity and is a unit at the prime in the valuation formula.
-/

namespace GrossCrossings.Directional.LensFraction46

open Finset

/-- An alternating finite difference of the reciprocal. -/
def frac (R w t : ℕ) : ℚ :=
  ∑ j ∈ range (t+1), (-1 : ℚ)^j * (t.choose j : ℚ) / (↑(R+w*j) : ℚ)

/-- Common denominator of the partial fractions. -/
def den (R w t : ℕ) : ℚ :=
  ∏ j ∈ range (t+1), (↑(R+w*j) : ℚ)

private theorem shift (R w t : ℕ) :
    frac R w (t+1) = frac R w t - frac (R+w) w t := by
  let F (m n a : ℕ) : ℚ := (-1 : ℚ)^n * (m.choose n : ℚ) / (↑(a+w*n) : ℚ)
  have h (j : ℕ) : F (t+1) (j+1) R = F t (j+1) R - F t j (R+w) := by
    unfold F
    rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ,
      show R + w * (j+1) = R+w + w*j by ring]
    ring
  have tail : (∑ j ∈ range (t+1), F t (j+1) R) + F (t+1) 0 R = frac R w t := by
    change _ = ∑ j ∈ range (t+1), F t j R
    rw [sum_range_succ' (fun j => F t j R) t, sum_range_succ (fun j => F t (j+1) R) t]
    simp [F]
  change (∑ j ∈ range (t+1+1), F (t+1) j R) = _ - ∑ j ∈ range (t+1), F t j (R+w)
  rw [sum_range_succ' _ (t+1)]
  simp_rw [h]
  rw [sum_sub_distrib, ← tail]
  ring

private theorem den_step (R w t : ℕ) :
    den R w (t+1) = den R w t * ↑(R + w*(t+1)) :=
  prod_range_succ _ _

private theorem den_shift (R w t : ℕ) :
    den R w (t+1) = den (R+w) w t * R := by
  unfold den
  rw [prod_range_succ' _ (t+1)]
  simp only [show ∀ j, R + w * (j+1) = R+w + w*j from fun j => by ring, mul_zero, add_zero]

theorem den_ne {R : ℕ} (hR : 0 < R) (w t : ℕ) : den R w t ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _
  exact Nat.cast_ne_zero.mpr (show R+w*j ≠ 0 by omega)

private theorem cleared {R : ℕ} (hR : 0 < R) (w t : ℕ) :
    frac R w t * den R w t = (w : ℚ)^t * (t.factorial : ℚ) := by
  induction t generalizing R with
  | zero =>
    have h : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    simpa [frac, den] using inv_mul_cancel₀ h
  | succ t ih =>
    rw [shift, sub_mul]
    nth_rw 1 [den_step]
    rw [den_shift, ← mul_assoc, ← mul_assoc, ih hR, ih (R := R+w) (by omega),
      Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Partial fraction identity with all denominators nonzero. -/
theorem identity {R : ℕ} (hR : 0 < R) (w t : ℕ) :
    frac R w t = (w : ℚ)^t * (t.factorial : ℚ) / den R w t :=
  (eq_div_iff (den_ne hR w t)).mpr (cleared hR w t)

theorem natural_identity {a : ℕ} (ha : 0 < a) (w t : ℕ) :
    (∑ j ∈ range (t+1), (-1 : ℚ)^j * (t.choose j : ℚ) / (↑(a+w*j) : ℚ)) =
      (w : ℚ)^t * (t.factorial : ℚ) / ↑(∏ j ∈ range (t+1), (a+w*j)) := by
  rw [Nat.cast_prod]
  exact identity ha w t

theorem frac_ne {a w : ℕ} (ha : 0 < a) (hw : 0 < w) (t : ℕ) :
    frac a w t ≠ 0 := by
  rw [identity ha]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hw.ne'))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))) (den_ne ha w t)

variable {p : ℕ} [Fact p.Prime]

theorem den_val {a : ℕ} (ha : 0 < a) (w t : ℕ) :
    padicValRat p (den a w t) = ↑(∑ j ∈ range (t+1), padicValNat p (a+w*j)) := by
  induction t with
  | zero => simp [den, padicValRat.of_nat]
  | succ t ih =>
    have hne : (↑(a+w*(t+1)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [den_step, padicValRat.mul (den_ne ha _ _) hne, ih, padicValRat.of_nat,
      sum_range_succ _ (t+1), Nat.cast_add]

/-- The step size is a p-adic unit, so only the factorial and the
    arithmetic progression contribute to the resulting valuation. -/
theorem valuation {a w : ℕ} (ha : 0 < a) (hw : ¬ p ∣ w) (t : ℕ) :
    padicValRat p (frac a w t) =
      (padicValNat p t.factorial : ℤ) - ↑(∑ j ∈ range (t+1), padicValNat p (a+w*j)) := by
  have hw' : (w : ℚ)^t ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (fun h => hw (h.symm ▸ dvd_zero p)))
  have ht : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  rw [identity ha, padicValRat.div (mul_ne_zero hw' ht) (den_ne ha _ _),
    padicValRat.mul hw' ht, padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hw, Nat.cast_zero, mul_zero, zero_add, den_val ha]

/-- Each divisor of the factorial coprime to the step divides the
product of a progression of the same length. -/
theorem progression_dvd {m w t : ℕ} (a : ℕ) (hc : w.Coprime m) (hd : m ∣ t.factorial) :
    m ∣ ∏ j ∈ range t, (a+w*j) := by
  obtain ⟨b,hb,he⟩ := Nat.chineseRemainder hc 0 a
  obtain ⟨n,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb
  have h (l : ℕ) : (∏ j ∈ range l, (a+w*j)) ≡ w^l * n.ascFactorial l [MOD m] := by
    induction l with
    | zero =>
      simp
      exact Nat.ModEq.rfl
    | succ l ih =>
      rw [prod_range_succ, Nat.ascFactorial_succ, pow_succ,
        show w ^ l * w * ((n+l) * n.ascFactorial l) =
          w ^ l * n.ascFactorial l * (w*n + w*l) by ring]
      exact ih.mul (he.symm.add_right (w*l))
  have hd' : m ∣ w^t * n.ascFactorial t :=
    dvd_mul_of_dvd_right (hd.trans (Nat.factorial_dvd_ascFactorial n t)) _
  exact Nat.modEq_zero_iff_dvd.mp ((h t).trans (Nat.modEq_zero_iff_dvd.mpr hd'))

/-- The excess over the factorial valuation is nonnegative. -/
theorem factorial_le {a w : ℕ} (ha : 0 < a) (hw : ¬ p ∣ w) (t : ℕ) :
    padicValNat p t.factorial ≤ ∑ j ∈ range (t+1), padicValNat p (a+w*j) := by
  have ht : p ^ padicValNat p t.factorial ∣ (t+1).factorial :=
    ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero t)).mpr le_rfl).trans
      (Nat.factorial_dvd_factorial (Nat.le_succ t))
  have hd := progression_dvd a ((Fact.out : p.Prime).coprime_pow_of_not_dvd hw) ht
  have hn : (∏ j ∈ range (t+1), (a+w*j)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j _ => by omega)
  have he := den_val (p := p) ha w t
  rw [den, ← Nat.cast_prod, padicValRat.of_nat] at he
  exact ((padicValNat_dvd_iff_le hn).mp hd).trans_eq (by exact_mod_cast he)

#print axioms factorial_le
#print axioms natural_identity
#print axioms frac_ne
#print axioms valuation

end GrossCrossings.Directional.LensFraction46
