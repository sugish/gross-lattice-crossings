import GrossCrossings.Directional.ArrivalLowLocal
import GrossCrossings.Directional.ReturnFactor

/-!
# Quadratic averages over units at every nonsquare modulus

Split off one prime power of odd exponent. Restriction of a primitive
additive character to that direct factor is primitive. Its average
vanishes by the local identity, independently of the other factor.
-/

namespace GrossCrossings.Directional.ArrivalLow

open Finset

noncomputable section

variable {m n : ℕ} [NeZero m] [NeZero n]

private def leftChar (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (ψ : AddChar (ZMod (m*n)) ℂ) : AddChar (ZMod m) ℂ where
  toFun a := ψ (e.symm (a,0))
  map_zero_eq_one' := by
    change ψ (e.symm 0) = 1
    rw [map_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [show (x+y, (0 : ZMod n)) = (x,0) + (y,0) by simp, map_add,
      AddChar.map_add_eq_mul]

private theorem left_primitive (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    {ψ : AddChar (ZMod (m*n)) ℂ} (hψ : ψ.IsPrimitive) : (leftChar e ψ).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro a ha
  have h : e.symm (a,0) = 0 := (hψ.zmod_char_eq_one_iff _ _).mp ha
  have h' := congrArg e h
  simpa using congrArg Prod.fst h'

omit [NeZero m] [NeZero n] in
private theorem split_char (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (ψ : AddChar (ZMod (m*n)) ℂ) (x : ZMod m) (y : ZMod n) :
    ψ (e.symm (x,y)) = leftChar e ψ x * ψ (e.symm (0,y)) := by
  change _ = ψ (e.symm (x,0)) * _
  rw [← AddChar.map_add_eq_mul, ← map_add]
  simp

omit [NeZero m] [NeZero n] in
private theorem split_unit (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (x : ZMod m) (y : ZMod n) : IsUnit (e.symm (x,y)) ↔ IsUnit x ∧ IsUnit y := by
  rw [isUnit_map_iff, Prod.isUnit_iff]

private theorem split_sum (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (ψ : AddChar (ZMod (m*n)) ℂ) :
    (∑ u : ZMod (m*n), if IsUnit u then ∑ t, ψ (u*t^2) else 0) =
    (∑ x : ZMod m, if IsUnit x then ∑ s, leftChar e ψ (x*s^2) else 0) *
    (∑ y : ZMod n, if IsUnit y then ∑ t, ψ (e.symm (0,y*t^2)) else 0) := by
  rw [← Equiv.sum_comp e.symm.toEquiv
    (fun u => if IsUnit u then ∑ t, ψ (u*t^2) else 0), Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  change (if IsUnit (e.symm (x,y)) then ∑ t, ψ (e.symm (x,y)*t^2) else 0) = _
  simp only [split_unit]
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · rw [if_pos ⟨hx,hy⟩, if_pos hx, if_pos hy]
      rw [← Equiv.sum_comp e.symm.toEquiv (fun t => ψ (e.symm (x,y)*t^2)),
        Fintype.sum_prod_type,sum_mul]
      refine sum_congr rfl (fun s _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      change ψ (e.symm (x,y)*e.symm (s,t)^2) = _
      rw [← map_pow, ← map_mul]
      exact split_char e ψ (x*s^2) (y*t^2)
    · simp [hy]
  · simp [hx]

/-- No parity hypothesis on d is required for the unit average itself. -/
theorem nonsquare_average {d : ℕ} [NeZero d] (hd : ¬ IsSquare d)
    {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive) :
    (∑ u : ZMod d, if IsUnit u then ∑ t, ψ (u*t^2) else 0) = 0 := by
  obtain ⟨q,k,r,hq,rfl,hcop⟩ := ReturnFactor.exists_prime_odd_power hd
  have : NeZero (q^(2*k+1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero r := ⟨right_ne_zero_of_mul (NeZero.ne (q^(2*k+1)*r))⟩
  let e := ZMod.chineseRemainder hcop
  rw [split_sum e ψ, prime_power hq _ (left_primitive e hψ), zero_mul]

end

end GrossCrossings.Directional.ArrivalLow
