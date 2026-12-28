import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier completion with a unit restriction

The cofactor D/a in the congruence need not be coprime to a.
-/

namespace GrossCrossings.Directional.GapUnits

open Finset AddChar ZMod ArithmeticFunction

variable {D : ℕ} [NeZero D]

private theorem indicator (u : ZMod D) :
    (∑ a ∈ D.divisors, if a ∣ u.val then (moebius a : ℂ) else 0) =
      if IsUnit u then 1 else 0 := by
  have hd : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [← Finset.sum_filter]
  have hs : D.divisors.filter (fun a => a ∣ u.val) = (u.val.gcd D).divisors := by
    ext a
    simp [Nat.mem_divisors, hd.ne', (Nat.gcd_pos_of_pos_right u.val hd).ne',
      Nat.dvd_gcd_iff, and_comm]
  rw [hs]
  have hm : (∑ a ∈ (u.val.gcd D).divisors, moebius a) =
      if u.val.gcd D = 1 then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hu : IsUnit u ↔ u.val.Coprime D := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime u.val D)
  rw [← Int.cast_sum, hm]
  simp [hu, Nat.Coprime]

/-- Summing a character over the multiples of a divisor. -/
theorem multiples (x : ZMod D) (a : ℕ) (ha : a ∈ D.divisors) :
    (∑ u : ZMod D, if a ∣ u.val then stdAddChar (x * u) else 0) =
      if (D / a) ∣ x.val then ((D / a : ℕ) : ℂ) else 0 := by
  have hav : a ∣ D := (Nat.mem_divisors.mp ha).1
  have hd : a * (D/a) = D := Nat.mul_div_cancel' hav
  have hp : 0 < a := Nat.pos_of_dvd_of_pos hav (Nat.pos_of_ne_zero (NeZero.ne D))
  have : NeZero (D/a) := ⟨by
    intro h
    rw [h, mul_zero] at hd
    exact NeZero.ne D hd.symm⟩
  rw [← sum_filter]
  symm
  calc
    _ = ∑ y : ZMod (D/a), stdAddChar (y * (x.val : ZMod (D/a))) := by
      rw [sum_mulShift _ (isPrimitive_stdAddChar (D/a)), ZMod.card]
      simp only [ZMod.natCast_eq_zero_iff]
      split <;> simp
    _ = _ := by
      let f (y : ZMod (D/a)) : ZMod D := ↑(a * y.val)
      have hf (y : ZMod (D/a)) : (f y).val = a * y.val := by
        apply ZMod.val_natCast_of_lt
        exact (Nat.mul_lt_mul_of_pos_left y.val_lt hp).trans_eq hd
      refine sum_bij (fun y _ => f y) ?_ ?_ ?_ ?_
      · intro y _
        simp [hf]
      · intro y _ z _ hy
        apply ZMod.val_injective
        exact Nat.eq_of_mul_eq_mul_left hp (by rw [← hf y, ← hf z, hy])
      · intro u hu
        have hv := (mem_filter.mp hu).2
        have hl : u.val / a < D / a := by
          apply Nat.lt_of_mul_lt_mul_left
          rw [Nat.mul_div_cancel' hv, hd]
          exact u.val_lt
        refine ⟨↑(u.val/a), mem_univ _, ZMod.val_injective _ ?_⟩
        rw [hf, ZMod.val_natCast_of_lt hl, Nat.mul_div_cancel' hv]
      · intro y _
        have he : (stdAddChar ((↑(y.val * x.val : ℕ) : ℤ) : ZMod (D/a))) =
            stdAddChar ((↑(a * y.val * x.val : ℕ) : ℤ) : ZMod D) := by
          rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
          congr 1
          push_cast
          have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
          have hda : ((D / a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (D/a)
          have heq := congrArg (Nat.cast : ℕ → ℂ) hd
          rw [Nat.cast_mul] at heq
          rw [← heq]
          field_simp
        rw [Int.cast_natCast, Int.cast_natCast] at he
        simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at he
        unfold f
        rw [Nat.cast_mul, mul_comm x]
        exact he

/-- The finite Fourier coefficient of the unit indicator. -/
theorem ramanujan (x : ZMod D) :
    (∑ u : ZMod D, if IsUnit u then stdAddChar (x * u) else 0) =
      (D : ℂ) * ∑ a ∈ D.divisors,
        if D/a ∣ x.val then (moebius a : ℂ) / a else 0 := by
  calc
    _ = ∑ a ∈ D.divisors, (moebius a : ℂ) *
        ∑ u : ZMod D, if a ∣ u.val then stdAddChar (x * u) else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      have h := congrArg (fun b : ℂ => b * stdAddChar (x * u)) (indicator u)
      simpa only [sum_mul, ite_mul, mul_ite, zero_mul, mul_zero, one_mul] using h.symm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [multiples x a ha]
      split
      · have hav := (Nat.mem_divisors.mp ha).1
        have hp := Nat.pos_of_dvd_of_pos hav (Nat.pos_of_ne_zero (NeZero.ne D))
        have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        have heq := congrArg (Nat.cast : ℕ → ℂ) (Nat.mul_div_cancel' hav)
        rw [Nat.cast_mul] at heq
        rw [← heq]
        field_simp
      · simp

/-- Orthogonality and divisor expansion for a congruence restricted to units. -/
theorem completion (g E c : ZMod D) :
    (∑ u : ZMod D, if IsUnit u ∧ g * u = E then stdAddChar (-(c * u)) else 0) =
      ∑ a ∈ D.divisors, (moebius a : ℂ) / a *
        ∑ t : ZMod D, if D/a ∣ (g * t - c).val then stdAddChar (-(t * E)) else 0 := by
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  apply mul_left_cancel₀ hd
  calc
    _ = ∑ u : ZMod D, ∑ t : ZMod D,
        if IsUnit u then stdAddChar (-(c * u) + t * (g * u - E)) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : IsUnit u
      · simp only [hu, true_and, if_true, AddChar.map_add_eq_mul, ← mul_sum]
        rw [sum_mulShift (g * u - E) (isPrimitive_stdAddChar D), ZMod.card]
        by_cases he : g * u = E
        · rw [if_pos he, he, sub_self, if_pos rfl, mul_comm]
        · rw [if_neg he, if_neg (sub_ne_zero.mpr he), Nat.cast_zero, mul_zero, mul_zero]
      · simp [hu]
    _ = _ := by
      rw [sum_comm]
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      have h := congrArg (fun b : ℂ => b * stdAddChar (-(t * E))) (ramanujan (g * t - c))
      simp only [mul_sum, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul,
        ← AddChar.map_add_eq_mul, mul_assoc] at h
      have he (u : ZMod D) : -(c * u) + t * (g * u - E) =
          (g * t - c) * u + -(t * E) := by ring
      simpa only [he, mul_ite, mul_zero, mul_assoc, mul_sum] using h

end GrossCrossings.Directional.GapUnits
