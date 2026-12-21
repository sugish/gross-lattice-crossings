import GrossTail24

/-!
# A signed average of logarithmic conductors at level 24

The characters with value +1 on 13 descend to level 12. The other
characters have conductor at least 8. Orthogonality balances the two
signs and the principal character improves the positive bound strictly.
-/

noncomputable section
namespace Conductor24

open DirichletCharacter GrossTail24 Finset
open scoped Classical

def weight (χ : Char24) : ℝ := if χ (13 : ZMod 24) = 1 then 1 else -1

theorem positive_iff (χ : Char24) : χ (13 : ZMod 24) = 1 ↔ χ.FactorsThrough 12 := by
  constructor
  · intro h
    apply (factorsThrough_iff_ker_unitsMap (show 12 ∣ 24 by decide)).mpr
    intro x hx
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, ← ZMod.natCast_val, Units.val_one,
      ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hx
    change x.val.val % 12 = 1 % 12 at hx
    have hlt : x.val.val < 24 := ZMod.val_lt _
    have cases : x.val.val = 1 ∨ x.val.val = 13 := by omega
    rw [← ZMod.natCast_zmod_val x.val]
    rcases cases with e | e
    · rw [e, Nat.cast_one, map_one]
    · simpa only [e, Nat.cast_ofNat] using h
  · rintro ⟨hd, ψ, rfl⟩
    let u : (ZMod 24)ˣ := ⟨13, 13, rfl, rfl⟩
    have hv : (ZMod.cast (u : ZMod 24) : ZMod 12) = 1 := by
      rw [← ZMod.natCast_val, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      change 13 % 12 = 1 % 12
      rfl
    exact (changeLevel_eq_cast_of_dvd ψ hd u).trans (by rw [hv, map_one])

theorem small_pos (χ : Char24) (h : χ (13 : ZMod 24) = 1) :
    χ.conductor ≤ 12 :=
  Nat.sInf_le ((mem_conductorSet_iff χ).mpr ((positive_iff χ).mp h))

theorem large_neg (χ : Char24) (h : χ (13 : ZMod 24) ≠ 1) :
    8 ≤ χ.conductor := by
  by_contra! hlt
  apply h
  apply (positive_iff χ).mpr
  have h12 : 12 ∣ 24 := by decide
  have aux : ∀ d : ℕ, d < 8 → d ∣ 24 → d ∣ 12 := by
    intro d hd hx
    interval_cases d <;> norm_num at *
  have hd : χ.conductor ∣ 12 := aux _ hlt χ.conductor_dvd_level
  refine ⟨h12, changeLevel hd χ.primitiveCharacter, ?_⟩
  rw [← changeLevel_trans, changeLevel_primitiveCharacter]

theorem weight_eq_re (χ : Char24) : weight χ = (χ (13 : ZMod 24)).re := by
  have hsq : (χ (13 : ZMod 24)) ^ 2 = 1 := by
    rw [sq, ← map_mul, show (13 : ZMod 24) * 13 = 1 from rfl, map_one]
  rcases sq_eq_one_iff.mp hsq with h | h <;> norm_num [weight,h]

theorem weight_sum : ∑ χ : Char24, weight χ = 0 := by
  simp_rw [weight_eq_re]
  have h : (13 : ZMod 24) ≠ 1 := by
    intro e
    have : (13 : ℕ) = 1 := congrArg ZMod.val e
    omega
  rw [← Complex.re_sum, sum_characters_eq_zero ℂ h, Complex.zero_re]

theorem card : Fintype.card Char24 = 8 := by
  rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity ℂ 24]
  decide

theorem weight_one : weight 1 = 1 := by
  have hu : IsUnit (13 : ZMod 24) := isUnit_of_dvd_one ⟨13, rfl⟩
  simp [weight, MulChar.one_apply hu]

theorem pointwise (χ : Char24) :
    weight χ * Real.log χ.conductor ≤
      (Real.log 12 - Real.log 8) / 2 + weight χ * ((Real.log 12 + Real.log 8) / 2)
        - (if χ = 1 then Real.log 12 else 0) := by
  by_cases hχ : χ = 1
  · subst χ
    rw [weight_one, conductor_one, Nat.cast_one, Real.log_one, ite_eq_left rfl]
    linarith
  rw [ite_eq_right hχ, weight]
  split
  · rename_i h
    have hp : (0:ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hu : (χ.conductor : ℝ) ≤ 12 := by exact_mod_cast small_pos χ h
    linarith [Real.log_le_log hp hu]
  · rename_i h
    have hl : (8:ℝ) ≤ χ.conductor := by exact_mod_cast large_neg χ h
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 8) hl]

theorem logSum_bound : (∑ χ : Char24, weight χ * Real.log χ.conductor) ≤
    3 * Real.log 12 - 4 * Real.log 8 := by
  refine (sum_le_sum (s := univ) fun χ _ => pointwise χ).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, weight_sum, sum_const, card_univ, card,
    nsmul_eq_mul, sum_ite_eq', ite_eq_left (mem_univ _)]
  norm_num
  linarith

theorem logSum_neg : (∑ χ : Char24,
    (if χ (13 : ZMod 24) = 1 then (1:ℝ) else -1) * Real.log χ.conductor) < 0 := by
  refine lt_of_le_of_lt logSum_bound ?_
  have h := Real.log_lt_log (by norm_num : 0 < (12:ℝ)^3)
    (by norm_num : (12:ℝ)^3 < (8:ℝ)^4)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact sub_neg.mpr h

end Conductor24
end

#print axioms Conductor24.positive_iff
#print axioms Conductor24.logSum_neg
