import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Totient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A bounded-index coset for the supply of planes

Use the two independent coordinates of a unit modulo `216*p`: its
residue modulo 216 and its quadratic character modulo `p`. We require
the first coordinate to be -1 and the negative of the second input to
be a nonsquare. The factor 216 forces every positive representative to
be at least 215 while retaining the required residue modulo 24.

This file has no analytic input.
-/

namespace GrossCrossings.Directional

private theorem coset_coprime {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Nat.Coprime 216 p := by
  have hprime := Fact.out (p := p.Prime)
  have hc : p.Coprime (2*3) := by
    rw [hprime.coprime_iff_not_dvd,hprime.dvd_mul]
    exact fun h => h.elim
      (fun e => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) e))
      (fun e => (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) e))
  exact hc.symm.pow_left 3

private theorem character_onto {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Function.Surjective (Units.map (quadraticChar (ZMod p)).toMonoidHom) := by
  intro u
  rcases Int.units_eq_one_or u with rfl|rfl
  · exact ⟨1,map_one _⟩
  · obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one
      (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    have hn : x ≠ 0 := by
      rintro rfl
      rw [quadraticChar_zero] at hx
      contradiction
    exact ⟨Units.mk0 x hn, Units.ext hx⟩

/-- Every integer in this coset satisfies both required congruence tests.
No primality or size condition on that integer is needed here. -/
theorem plane_coset {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∃ (H : Subgroup (ZMod (216*p))ˣ) (a : (ZMod (216*p))ˣ), H.index = 144 ∧
      ∀ (q : ℕ) (hq : q.Coprime (216*p)), a⁻¹ * ZMod.unitOfCoprime q hq ∈ H →
        q % 216 = 215 ∧ legendreSym p (-(q:ℤ)) = -1 := by
  let R := ZMod.chineseRemainder (coset_coprime hp)
  let E : (ZMod (216*p))ˣ ≃* (ZMod 216)ˣ × (ZMod p)ˣ :=
    (Units.mapEquiv R.toMulEquiv).trans MulEquiv.prodUnits
  let χ : (ZMod p)ˣ →* ℤˣ := Units.map (quadraticChar (ZMod p)).toMonoidHom
  let f := ((MonoidHom.id (ZMod 216)ˣ).prodMap χ).comp E.toMonoidHom
  have hf : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨w,hw⟩ := character_onto hp v
    refine ⟨E.symm (u,w), ?_⟩
    rw [Prod.ext_iff]
    change (E (E.symm (u,w))).1 = u ∧ χ (E (E.symm (u,w))).2 = v
    rw [E.apply_symm_apply]
    exact ⟨rfl,hw⟩
  have hi : f.ker.index = 144 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf,
      Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Fintype.card_units_int]
    decide +kernel
  obtain ⟨a,ha⟩ := hf (-1,(-1 : ℤˣ) * (χ (-1))⁻¹)
  refine ⟨f.ker,a,hi,?_⟩
  intro q hq h
  let z := ZMod.unitOfCoprime q hq
  have hz : f z = (-1,(-1 : ℤˣ) * (χ (-1))⁻¹) := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at h
    exact h.symm.trans ha
  have hcrt : R (z : ZMod (216*p)) = ((q : ZMod 216),(q : ZMod p)) := by
    rw [show (z : ZMod (216*p)) = q from ZMod.coe_unitOfCoprime q hq,map_natCast]
    rfl
  constructor
  · have e : (q : ZMod 216) = -1 := by
      calc
        (q : ZMod 216) = ((E z).1 : ZMod 216) := congrArg Prod.fst hcrt.symm
        _ = -1 := congrArg (fun u : (ZMod 216)ˣ × ℤˣ => (u.1 : ZMod 216)) hz
    rw [← ZMod.val_natCast,e]
    exact ZMod.val_neg_one 215
  · have e : ((E z).2 : ZMod p) = q := congrArg Prod.snd hcrt
    have e' : χ (E z).2 = (-1 : ℤˣ) * (χ (-1))⁻¹ := congrArg Prod.snd hz
    have hn : χ ((E z).2 * -1) = -1 := by rw [map_mul,e',inv_mul_cancel_right]
    have hv : quadraticChar (ZMod p) (((E z).2 : ZMod p) * -1) = -1 :=
      congrArg (fun u : ℤˣ => (u : ℤ)) hn
    simpa [legendreSym,e] using hv

end GrossCrossings.Directional
