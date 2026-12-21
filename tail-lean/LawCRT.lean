import Mathlib

/-!
# Unit classes for the lower tail

Given a finite set of primes at least five, the unit residue class
modulo 24 and those modulo the individual primes can be chosen
independently. The two projection formulas identify every coordinate
of a class represented by the same natural number.
-/

noncomputable section
namespace LowerLaw

variable (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q)

private theorem coprime24 {q : ℕ} (hp : Nat.Prime q) (hq : 5 ≤ q) :
    Nat.Coprime 24 q := by
  have h2 := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h3 := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  exact (h2.pow_left 3).mul_left h3

include hQ in
theorem modulus_pos : 0 < 24 * ∏ q ∈ Q, q := by
  exact Nat.mul_pos (by decide) (Finset.prod_pos fun q hq => (hQ q hq).1.pos)

private def ringCRT (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q) :
    ZMod (24 * ∏ q ∈ Q, q) ≃+* (ZMod 24 × (∀ i : ↥Q, ZMod (i : ℕ))) := by
  have h24 : Nat.Coprime 24 (∏ q ∈ Q, q) :=
    Nat.coprime_prod_right_iff.mpr fun q hq => coprime24 (hQ q hq).1 (hQ q hq).2
  have hp : Pairwise fun i j : ↥Q => Nat.Coprime i.val j.val := by
    intro i j hij
    exact (Nat.coprime_primes (hQ i i.property).1 (hQ j j.property).1).mpr
      (fun e => hij (Subtype.ext e))
  have he : (∏ q ∈ Q, q) = ∏ i : ↥Q, (i : ℕ) :=
    (Finset.prod_coe_sort Q (fun q => q)).symm
  exact (ZMod.chineseRemainder h24).trans
    (RingEquiv.prodCongr (RingEquiv.refl _)
      ((ZMod.ringEquivCongr he).trans (ZMod.prodEquivPi (fun i : ↥Q => i.val) hp)))

/-- A unit class is equivalent to the tuple of its local unit classes. -/
def unitCRT (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q) :
    (ZMod (24 * ∏ q ∈ Q, q))ˣ ≃ ((ZMod 24)ˣ × (∀ i : ↥Q, (ZMod (i : ℕ))ˣ)) :=
  (Units.mapEquiv (ringCRT Q hQ).toMulEquiv).toEquiv.trans
    (MulEquiv.prodUnits.toEquiv.trans
      (Equiv.prodCongr (Equiv.refl _) MulEquiv.piUnits.toEquiv))

theorem unitCRT_fst (u : (ZMod (24 * ∏ q ∈ Q, q))ˣ) (p : ℕ) (hu : u.val = p) :
    (unitCRT Q hQ u).1.val = p := by
  change (ringCRT Q hQ u.val).1 = _
  rw [hu, map_natCast]
  rfl

theorem unitCRT_snd (u : (ZMod (24 * ∏ q ∈ Q, q))ˣ) (p : ℕ) (hu : u.val = p) (i : ↥Q) :
    ((unitCRT Q hQ u).2 i).val = p := by
  change (ringCRT Q hQ u.val).2 i = _
  rw [hu, map_natCast]
  rfl

end LowerLaw
end

#print axioms LowerLaw.modulus_pos
#print axioms LowerLaw.unitCRT
#print axioms LowerLaw.unitCRT_fst
#print axioms LowerLaw.unitCRT_snd
