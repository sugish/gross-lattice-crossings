import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Primitive singular binary symmetric blocks

The local input in §9 of joint-moment-v21.md. The coordinates are the
two diagonal entries a,b and the off-diagonal entry u. Over a prime
power, primitivity means at least one entry is a unit. The two unit
charts give the counts at all levels without a lifting argument.
-/

namespace GrossCrossings.Directional.JointLocal

open Finset
open scoped Classical

noncomputable section

variable (R : Type*) [CommRing R] [Fintype R]

def units : Finset R := univ.filter IsUnit

def primitive : Finset (R × R × R) :=
  ((units R)ᶜ ×ˢ ((units R)ᶜ ×ˢ (units R)ᶜ))ᶜ

def singular : Finset (R × R × R) :=
  (primitive R).filter (fun z => z.1 * z.2.1 = z.2.2 ^ 2)

private def firstChart : Finset (R × R × R) :=
  univ.filter (fun z => IsUnit z.1 ∧ z.1 * z.2.1 = z.2.2 ^ 2)

private def secondChart : Finset (R × R × R) :=
  univ.filter (fun z => IsUnit z.2.1 ∧ ¬ IsUnit z.2.2 ∧ z.1 * z.2.1 = z.2.2 ^ 2)

theorem mem_primitive (a b u : R) :
    (a,b,u) ∈ primitive R ↔ IsUnit a ∨ IsUnit b ∨ IsUnit u := by
  simp [primitive, units]
  tauto

theorem mem_singular (a b u : R) :
    (a,b,u) ∈ singular R ↔ (IsUnit a ∨ IsUnit b ∨ IsUnit u) ∧ a*b = u^2 := by
  simp only [singular, mem_filter, mem_primitive]

theorem card_units : (units R).card = Fintype.card Rˣ := by
  symm
  rw [← card_univ]
  refine card_bij (fun z _ => (z : R)) ?_ ?_ ?_
  · exact fun z _ => mem_filter.mpr ⟨mem_univ _, z.isUnit⟩
  · exact fun _ _ _ _ h => Units.ext h
  · intro a ha
    obtain ⟨z, hz⟩ := (mem_filter.mp ha).2
    exact ⟨z, mem_univ _, hz⟩

private theorem split :
    singular R = firstChart R ∪ secondChart R ∧
      Disjoint (firstChart R) (secondChart R) := by
  constructor
  · ext ⟨a,b,u⟩
    simp only [mem_singular, mem_union, firstChart, secondChart, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨h, hd⟩
      by_cases ha : IsUnit a
      · exact Or.inl ⟨ha, hd⟩
      have hu : ¬IsUnit u := by
        intro h'
        exact ha (isUnit_of_mul_isUnit_left (show IsUnit (a*b) by rw [hd]; exact h'.pow 2))
      exact Or.inr ⟨(h.resolve_left ha).resolve_right hu, hu, hd⟩
    · rintro (⟨ha,hd⟩ | ⟨hb,_,hd⟩)
      · exact ⟨Or.inl ha,hd⟩
      · exact ⟨Or.inr (Or.inl hb),hd⟩
  · rw [disjoint_left]
    rintro ⟨a,b,u⟩ ha hb
    obtain ⟨hna, hd⟩ := (mem_filter.mp ha).2
    obtain ⟨hnb, hu, _⟩ := (mem_filter.mp hb).2
    have h := hna.mul hnb
    rw [hd, pow_two] at h
    exact hu (isUnit_of_mul_isUnit_left h)

private theorem card_first :
    (firstChart R).card = Fintype.card Rˣ * Fintype.card R := by
  symm
  rw [← Fintype.card_prod, ← card_univ]
  refine card_bij (fun z _ => ((z.1 : R), (↑(z.1⁻¹) : R) * z.2^2, z.2)) ?_ ?_ ?_
  · rintro ⟨a,u⟩ _
    exact mem_filter.mpr ⟨mem_univ _, a.isUnit, by simp [← mul_assoc]⟩
  · rintro ⟨a,u⟩ _ ⟨b,v⟩ _ h
    exact Prod.ext (Units.ext (congrArg Prod.fst h)) (congrArg (fun z => z.2.2) h)
  · rintro ⟨a,b,u⟩ h
    obtain ⟨⟨z, hz⟩, hd⟩ := (mem_filter.mp h).2
    change (z : R) = a at hz
    change a*b = u^2 at hd
    subst a
    exact ⟨(z,u), mem_univ _, by simp [← hd, ← mul_assoc]⟩

private theorem card_second :
    (secondChart R).card = Fintype.card Rˣ * (Fintype.card R - Fintype.card Rˣ) := by
  symm
  have hcard : ((univ : Finset Rˣ) ×ˢ (units R)ᶜ).card =
      Fintype.card Rˣ * (Fintype.card R - Fintype.card Rˣ) := by
    rw [card_product, card_univ, card_compl, card_units]
  rw [← hcard]
  refine card_bij (fun z _ => ((↑(z.1⁻¹) : R) * z.2^2, (z.1 : R), z.2)) ?_ ?_ ?_
  · rintro ⟨b,u⟩ h
    have hu : ¬ IsUnit u := by simpa [units] using (mem_product.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, b.isUnit, hu, ?_⟩
    change (↑(b⁻¹) : R) * u^2 * ↑b = u^2
    rw [mul_comm _ (b : R), ← mul_assoc, b.mul_inv, one_mul]
  · rintro ⟨a,u⟩ _ ⟨b,v⟩ _ h
    exact Prod.ext (Units.ext (congrArg (fun z => z.2.1) h)) (congrArg (fun z => z.2.2) h)
  · rintro ⟨a,b,u⟩ h
    obtain ⟨⟨z, hz⟩, hu, hd⟩ := (mem_filter.mp h).2
    change (z : R) = b at hz
    change a*b = u^2 at hd
    subst b
    refine ⟨(z,u), mem_product.mpr ⟨mem_univ _, by simpa [units] using hu⟩, ?_⟩
    rw [mul_comm a] at hd
    simp [← hd, ← mul_assoc]

theorem card_primitive :
    (primitive R).card = Fintype.card R ^ 3 - (Fintype.card R - Fintype.card Rˣ)^3 := by
  simp only [primitive, card_compl, card_product, Fintype.card_prod, card_units]
  rw [pow_succ, pow_succ _ 2, pow_two, pow_two, mul_assoc, mul_assoc]

theorem card_singular :
    (singular R).card = Fintype.card R ^ 2 - (Fintype.card R - Fintype.card Rˣ)^2 := by
  rw [(split R).1, card_union_of_disjoint (split R).2, card_first, card_second]
  have hle : Fintype.card Rˣ ≤ Fintype.card R := by
    rw [← card_units]
    exact card_le_univ _
  have he := Nat.sub_add_cancel hle
  apply Nat.eq_sub_of_add_eq
  calc
    _ = (Fintype.card R - Fintype.card Rˣ + Fintype.card Rˣ)^2 := by
      nth_rw 1 [← he]
      ring
    _ = _ := by rw [he]

variable {p : ℕ} [Fact p.Prime]

theorem card_nonunits (k : ℕ) :
    p^(k+1) - Nat.totient (p^(k+1)) = p^k := by
  have hp : Nat.Prime p := Fact.out
  rw [Nat.totient_prime_pow_succ hp,
    pow_succ, Nat.mul_sub, Nat.mul_one]
  exact Nat.sub_sub_self (Nat.le_mul_of_pos_right _ hp.pos)

theorem primitive_prime_power (k : ℕ) :
    (primitive (ZMod (p^(k+1)))).card = (p^k)^3 * (p^3 - 1) := by
  rw [card_primitive, ZMod.card, ZMod.card_units_eq_totient, card_nonunits (p := p) k,
    pow_succ p k, mul_pow,
    Nat.mul_sub, Nat.mul_one]

theorem singular_prime_power (k : ℕ) :
    (singular (ZMod (p^(k+1)))).card = (p^k)^2 * (p^2 - 1) := by
  rw [card_singular, ZMod.card, ZMod.card_units_eq_totient, card_nonunits (p := p) k,
    pow_succ p k, mul_pow,
    Nat.mul_sub, Nat.mul_one]

/-- Over a prime field these are exactly the nonzero rank-one symmetric blocks. -/
theorem nonzero_singular_prime :
    ((univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun z => z ≠ 0 ∧ z.1 * z.2.1 = z.2.2 ^ 2)).card = p^2 - 1 := by
  have h : (univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun z => z ≠ 0 ∧ z.1 * z.2.1 = z.2.2 ^ 2) = singular (ZMod p) := by
    ext ⟨a,b,u⟩
    simp only [mem_filter, mem_univ, true_and, mem_singular, isUnit_iff_ne_zero,
      ne_eq, Prod.mk_eq_zero]
    tauto
  have hp : Nat.Prime p := Fact.out
  rw [h, card_singular, ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime hp,
    Nat.sub_sub_self hp.one_le, one_pow]

/-- The local density conditional on primitivity, with positive exponent k+1. -/
theorem density_prime_power (k : ℕ) :
    ((singular (ZMod (p^(k+1)))).card : ℚ) /
      ((primitive (ZMod (p^(k+1)))).card : ℚ) =
      ((p : ℚ)^2 - 1) / ((p : ℚ)^3 - 1) / (p : ℚ)^k := by
  have hp : Nat.Prime p := Fact.out
  have hk : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [singular_prime_power, primitive_prime_power]
  push_cast [Nat.cast_sub (show 1 ≤ p^2 from Nat.one_le_pow 2 p hp.pos),
    Nat.cast_sub (show 1 ≤ p^3 from Nat.one_le_pow 3 p hp.pos)]
  rw [mul_div_mul_comm, div_eq_mul_inv]
  field_simp

end

end GrossCrossings.Directional.JointLocal
