import GrossCrossings.Directional.LensConeModel59

/-! # A rank-one projector determines a unit vector up to phase

This records the projective point even when the radial tensor is zero.
-/

namespace GrossCrossings.Directional.LensCone59

open LensSphere31
open scoped ComplexConjugate

theorem phase {n : ℕ} (x y : S n)
    (h : ∀ i j, x.val i * conj (x.val j) = y.val i * conj (y.val j)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ y.val = a • x.val := by
  have hn : ∃ j, y.val j ≠ 0 := by
    by_contra! hy
    exact ne_zero_of_mem_unit_sphere y (PiLp.ext hy)
  obtain ⟨j, hj⟩ := hn
  have hd : conj (y.val j) ≠ 0 := by
    exact fun he => hj ((map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he)
  let a := conj (x.val j) / conj (y.val j)
  have hy : y.val = a • x.val := by
    apply PiLp.ext
    intro i
    change y.val i = a * x.val i
    rw [mul_comm a]
    unfold a
    rw [← mul_div_assoc]
    exact (eq_div_iff hd).mpr (h i j).symm
  refine ⟨a, ?_, hy⟩
  have he := congrArg norm hy
  rw [norm_smul, mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp y.property, mul_one] at he
  exact he.symm

#print axioms phase

end GrossCrossings.Directional.LensCone59
