import GrossCrossings.Directional.ArrivalLowBlock

/-!
# Cancellation over frequencies at moduli with a repeated factor

Let h be nonzero modulo d with h²=0. Every 1+kh is a unit. Multiplying
the frequency j by (1+kh)² preserves the complete quadratic sum, by a
change of variables. The remaining phase picks up a nontrivial additive
character of k, which averages to zero. The binary block is arbitrary.
-/

namespace GrossCrossings.Directional.ArrivalLow

open Finset

noncomputable section

variable {d : ℕ} [NeZero d]

/-- The normalized complete sum of Section 2, with frequency j. -/
def B (ψ : AddChar (ZMod d) ℂ) (j : ZMod d) (C : Block d) : ℂ :=
  ((d : ℂ)^2)⁻¹ * ∑ v : Pair d, ψ (j * (2 : ZMod d)⁻¹ * Q C v)

private theorem B_invariant (ψ : AddChar (ZMod d) ℂ) (C : Block d)
    (j : ZMod d) (a : (ZMod d)ˣ) : B ψ (j * (a : ZMod d)^2) C = B ψ j C := by
  unfold B
  congr 1
  let f (v : Pair d) : Pair d := (↑a*v.1, ↑a*v.2)
  have hf : Function.Bijective f := by
    let g (v : Pair d) : Pair d := (↑a⁻¹*v.1, ↑a⁻¹*v.2)
    exact Function.bijective_iff_has_inverse.mpr
      ⟨g,fun v => by simp [g,f,← mul_assoc],fun v => by simp [g,f,← mul_assoc]⟩
  refine Fintype.sum_bijective f hf _ _ (fun v => ?_)
  congr 1
  simp only [Q,f]
  ring

private def freq (ψ : AddChar (ZMod d) ℂ) (p : ZMod d) (C : Block d)
    (j : (ZMod d)ˣ) : ℂ := ψ ((j : ZMod d) * p) * B ψ j C

private theorem reindex (ψ : AddChar (ZMod d) ℂ) (p : ZMod d) (C : Block d)
    {h : ZMod d} (hh : h^2 = 0) (k : ZMod d) :
    (∑ j, freq ψ p C j) =
      ∑ j : (ZMod d)ˣ, ψ (k*(h*(2*(j : ZMod d)*p))) * freq ψ p C j := by
  have hmul : (1+k*h)*(1-k*h) = 1 := by linear_combination -k^2 * hh
  let a : (ZMod d)ˣ := ⟨1+k*h,1-k*h,hmul,(mul_comm _ _).trans hmul⟩
  refine Eq.trans (Fintype.sum_bijective _ (Group.mulRight_bijective (a^2)) _ _
    (fun _ => rfl)).symm ?_
  refine sum_congr rfl (fun j _ => ?_)
  rw [freq, Units.val_mul, Units.val_pow_eq_pow_val, B_invariant, freq, ← mul_assoc,
    ← AddChar.map_add_eq_mul]
  congr 2
  change (j : ZMod d) * (1+k*h)^2 * p = _
  linear_combination (j : ZMod d) * k^2 * p * hh

/-- The frequency sum vanishes for every block at a nonsquarefree odd modulus. -/
theorem repeated_factor (hd : Odd d) {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive)
    {p : ZMod d} (hp : IsUnit p) (C : Block d) {q : ℕ} (hq : 1 < q) (hq' : q^2 ∣ d) :
    (∑ j : (ZMod d)ˣ, ψ ((j : ZMod d) * p) * B ψ j C) = 0 := by
  obtain ⟨r,hr⟩ := hq'
  let h : ZMod d := ↑(q*r)
  have hn : h ≠ 0 := by
    have hr' : 0 < r := Nat.pos_of_ne_zero (by
      intro he
      exact NeZero.ne d (by rw [hr,he,mul_zero]))
    have hl : q*r < d := by
      rw [hr,sq]
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hr'
    exact fun h0 => hl.not_ge (Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hh : h^2 = 0 := by
    unfold h
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨r,by rw [hr]; ring⟩
  have h2 : IsUnit (2 : ZMod d) := by
    rw [← Nat.cast_two, ZMod.isUnit_iff_coprime]
    exact hd.coprime_two_left
  have hz : (∑ _k : ZMod d, ∑ j, freq ψ p C j) = 0 := by
    rw [sum_congr rfl (fun k _ => reindex ψ p C hh k), sum_comm]
    apply sum_eq_zero
    intro j _
    have hunit := (h2.mul j.isUnit).mul hp
    have hne : h * (2 * (j : ZMod d) * p) ≠ 0 :=
      fun he => hn (hunit.mul_right_cancel (he.trans (zero_mul _).symm))
    rw [← sum_mul, AddChar.sum_mulShift _ hψ, if_neg hne, Nat.cast_zero, zero_mul]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast NeZero.ne d)

end

end GrossCrossings.Directional.ArrivalLow
