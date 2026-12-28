import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# The complete unit average at an odd exponent

For a primitive additive character on a ring of order `q^(2m+1)`, transfer a
factor q from the coefficient of a quadratic phase to its variable. After
orthogonality the two tests are equivalent by parity of valuations. Both
changes of variables have the same fibre size, so all unit coefficients
cancel in aggregate. No evaluation of a Gauss sum is required.
-/

namespace GrossCrossings.Directional.ArrivalLow

open Finset

noncomputable section

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

private def weight (p y : R) : ℂ := ∑ x : R, if p*x = y then (1 : ℂ) else 0

private theorem weight_ne (p : R) : weight p 0 ≠ 0 := by
  let S := univ.filter (fun x : R => p*x = 0)
  have hs : S.Nonempty := ⟨0,by simp [S]⟩
  have h : weight p 0 = S.card := by
    unfold weight S
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h]
  exact_mod_cast (card_pos.mpr hs).ne'

private theorem weight_eq (p y : R) (hy : ∃ z, p*z = y) : weight p y = weight p 0 := by
  obtain ⟨z,rfl⟩ := hy
  unfold weight
  exact Fintype.sum_bijective _ (AddGroup.addLeft_bijective (-z)) _ _ (fun x => by
    simp only [mul_add, mul_neg, neg_add_eq_zero,eq_comm])

private theorem sum_map (p : R) (f : R → ℂ) :
    (∑ x, f (p*x)) = ∑ y, weight p y * f y := by
  simp only [weight, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem local_vanish [Nontrivial R] (p : R) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (hu : ∀ x, (∃ z, p*z = x) ↔ ¬ IsUnit x)
    (hodd : ∀ x, p*x^2 = 0 ↔ (p*x)^2 = 0) :
    (∑ u : R, if IsUnit u then ∑ t : R, ψ (u*t^2) else 0) = 0 := by
  classical
  let F (u : R) := ∑ t : R, ψ (u*t^2)
  let G (t : R) := ∑ u : R, ψ (u*t^2)
  have hswap : (∑ x, F (p*x)) = ∑ x, G (p*x) := by
    unfold F G
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    simp_rw [show ∀ u : R, p*u*x^2 = u*(p*x^2) from fun u => by ring]
    rw [AddChar.sum_mulShift _ hψ, AddChar.sum_mulShift _ hψ, if_congr (hodd x) rfl rfl]
  have hall : (∑ x, G x) = ∑ x, F x := sum_comm
  have hleft : (∑ x, F (p*x)) = weight p 0 * ∑ x, if IsUnit x then 0 else F x := by
    rw [sum_map, mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : IsUnit x
    · have hn : ∀ z, p*z ≠ x := not_exists.mp (mt (hu x).mp (not_not.mpr h))
      simp [h,weight,hn]
    · rw [if_neg h, weight_eq p x ((hu x).mpr h)]
  have hright : (∑ x, G (p*x)) = weight p 0 * ∑ x, G x := by
    rw [sum_map,mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : IsUnit x
    · have hg : G x = 0 := by
        unfold G
        rw [AddChar.sum_mulShift _ hψ, if_neg (show x^2 ≠ 0 from (h.pow 2).ne_zero), Nat.cast_zero]
      rw [hg, mul_zero, mul_zero]
    · rw [weight_eq p x ((hu x).mpr h)]
  rw [hleft,hright,hall] at hswap
  have h' := mul_left_cancel₀ (weight_ne p) hswap
  rw [← sub_eq_zero] at h'
  have he : (∑ x, F x) - (∑ x, if IsUnit x then 0 else F x) = 0 := by
    rw [← neg_sub, h', neg_zero]
  rw [← sum_sub_distrib] at he
  refine Eq.trans (sum_congr rfl (fun x _ => ?_)) he
  by_cases h : IsUnit x <;> simp [h,F]

private theorem power_test {q : ℕ} (hq : q.Prime) (m n : ℕ) :
    q^(2*m+1) ∣ q*n^2 ↔ q^(2*m+1) ∣ (q*n)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [hq.pow_dvd_iff_le_factorization (mul_ne_zero hq.ne_zero (pow_ne_zero _ hn)),
    hq.pow_dvd_iff_le_factorization (pow_ne_zero _ (mul_ne_zero hq.ne_zero hn)),
    Nat.factorization_mul hq.ne_zero (pow_ne_zero _ hn), Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_mul hq.ne_zero hn]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self]
  omega

/-- Complete quadratic unit average on an odd power of a prime. -/
theorem prime_power {q m : ℕ} (hq : q.Prime) [NeZero (q^(2*m+1))]
    (ψ : AddChar (ZMod (q^(2*m+1))) ℂ) (hψ : ψ.IsPrimitive) :
    (∑ u : ZMod (q^(2*m+1)), if IsUnit u then ∑ t, ψ (u*t^2) else 0) = 0 := by
  have : Fact (1 < q^(2*m+1)) := ⟨one_lt_pow₀ hq.one_lt (by omega)⟩
  refine local_vanish (q : ZMod (q^(2*m+1))) ψ hψ ?_ ?_
  · intro x
    constructor
    · rintro ⟨z,rfl⟩ h
      exact ZMod.prime_natCast_not_isUnit_pow hq (by omega) (isUnit_of_mul_isUnit_left h)
    · intro h
      have hq' : q ∣ x.val := by
        by_contra h'
        have h'' := (ZMod.isUnit_natCast_iff_not_dvd_pow hq (show 0<2*m+1 by omega)).mpr h'
        rw [ZMod.natCast_zmod_val] at h''
        exact h h''
      obtain ⟨k,hk⟩ := hq'
      refine ⟨k,?_⟩
      rw [← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]
  intro x
  have he := power_test hq m x.val
  rwa [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_zmod_val] at he

end

end GrossCrossings.Directional.ArrivalLow
