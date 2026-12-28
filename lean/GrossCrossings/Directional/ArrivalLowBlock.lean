import GrossCrossings.Directional.ArrivalLowCRT

/-!
# Unit action on singular binary blocks

A unit represented by Q gives a direction in which the rank-one form
can be completed to a square. Translating by all multiples of that
direction reduces the unit average to the one-dimensional calculation.
-/

namespace GrossCrossings.Directional.ArrivalLow

open Finset

noncomputable section

abbrev Block (d : ℕ) := ZMod d × ZMod d × ZMod d
abbrev Pair (d : ℕ) := ZMod d × ZMod d

variable {d : ℕ}

def Q (C : Block d) (v : Pair d) : ZMod d :=
  C.2.1 * v.1^2 - 2 * C.2.2 * v.1 * v.2 + C.1 * v.2^2

def singular (C : Block d) : Prop := C.1 * C.2.1 - C.2.2^2 = 0

def shift (e : Pair d) (t : ZMod d) : Pair d := (t*e.1,t*e.2)

private theorem line_square (C : Block d) (hc : singular C) (e v : Pair d)
    (he : IsUnit (Q C e)) : ∃ c : ZMod d, ∀ t, Q C (v + shift e t) = Q C e * (t+c)^2 := by
  let s := C.2.1 * e.1 * v.1 - C.2.2 * (e.1*v.2 + e.2*v.1) + C.1 * e.2 * v.2
  have hh : ∃ c, Q C e * c = s := by
    obtain ⟨u,hu⟩ := he
    exact ⟨↑u⁻¹ * s,by rw [← hu, ← mul_assoc,Units.mul_inv,one_mul]⟩
  obtain ⟨c,h⟩ := hh
  refine ⟨c,fun t => he.mul_left_cancel ?_⟩
  rw [← mul_assoc, ← sq, ← mul_pow, mul_add,h]
  unfold singular at hc
  simp only [Q, shift, Prod.fst_add, Prod.snd_add, s]
  linear_combination (e.1*v.2-e.2*v.1)^2 * hc

variable [NeZero d]

theorem primitive_shift {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive)
    {a : ZMod d} (ha : IsUnit a) : (ψ.mulShift a).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro t ht
  rw [AddChar.mulShift_apply, hψ.zmod_char_eq_one_iff] at ht
  exact ha.mul_left_cancel (ht.trans (mul_zero _).symm)

private def unitSum (ψ : AddChar (ZMod d) ℂ) (C : Block d) (v : Pair d) : ℂ :=
  ∑ u : ZMod d, if IsUnit u then ψ (u * Q C v) else 0

private theorem line_cancel (hd : ¬ IsSquare d) {ψ : AddChar (ZMod d) ℂ}
    (hψ : ψ.IsPrimitive) (C : Block d) (hc : singular C) (e : Pair d)
    (he : IsUnit (Q C e)) (v : Pair d) :
    ∑ t, unitSum ψ C (v + shift e t) = 0 := by
  obtain ⟨c, h⟩ := line_square C hc e v he
  unfold unitSum
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (fun u _ => ?_))
    (nonsquare_average hd (primitive_shift hψ he))
  by_cases hu : IsUnit u
  · simp only [if_pos hu]
    refine Fintype.sum_bijective _ (AddGroup.addRight_bijective c) _ _ (fun t => ?_)
    rw [h,AddChar.mulShift_apply]
    congr 1
    ring
  · simp [hu]

/-- The full unit orbit cancels on each singular block representing a unit. -/
theorem block_average (hd : ¬ IsSquare d) {ψ : AddChar (ZMod d) ℂ}
    (hψ : ψ.IsPrimitive) (C : Block d) (hc : singular C) (e : Pair d)
    (he : IsUnit (Q C e)) :
    (∑ u : ZMod d, if IsUnit u then ∑ v : Pair d, ψ (u * Q C v) else 0) = 0 := by
  have hz : (∑ v, ∑ t, unitSum ψ C (v + shift e t)) = 0 :=
    sum_eq_zero (fun v _ => line_cancel hd hψ C hc e he v)
  rw [sum_comm] at hz
  have htr (t : ZMod d) : (∑ v, unitSum ψ C (v + shift e t)) = ∑ v, unitSum ψ C v :=
    Fintype.sum_bijective _ (AddGroup.addRight_bijective (shift e t)) _ _ (fun _ => rfl)
  simp_rw [htr] at hz
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hz
  have hs := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast NeZero.ne d)
  unfold unitSum at hs
  rw [sum_comm] at hs
  refine Eq.trans (sum_congr rfl (fun u _ => ?_)) hs
  by_cases hu : IsUnit u <;> simp [hu]

end

end GrossCrossings.Directional.ArrivalLow
