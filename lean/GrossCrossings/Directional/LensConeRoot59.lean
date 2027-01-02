import GrossCrossings.Directional.LensConeDisk59

/-! # Recovering the allowed phase on a disk fiber

Once the two representatives lie on the same line, one nonzero
coordinate repeated p times detects the pth power of the scalar.
-/

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

theorem root {p n : ℕ} [NeZero p] (r : unitInterval) (x y : S n) (a : ℂ)
    (ha : y.val = a • x.val)
    (h : ∀ σ : Fin p → Fin n, radialCoord σ r x = radialCoord σ r y) :
    r = 0 ∨ ∃ c : C p, a = (c.val : ℂ) := by
  by_cases hr : r = 0
  · exact .inl hr
  right
  obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! hz
    exact ne_zero_of_mem_unit_sphere x (PiLp.ext hz)
  have he := h (fun _ => i)
  simp only [radialCoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ha, PiLp.smul_apply, smul_eq_mul, mul_pow] at he
  have hr' : r.val ≠ (0 : ℝ) := fun hz => hr (Subtype.ext hz)
  have hu : a ^ p = 1 := by
    have he' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr') he
    apply mul_right_cancel₀ (pow_ne_zero p hi)
    rw [← he', one_mul]
  have hne : a ≠ 0 := by
    intro az
    rw [az, zero_pow (NeZero.ne p)] at hu
    exact zero_ne_one hu
  refine ⟨⟨Units.mk0 a hne, ?_⟩, rfl⟩
  change (Units.mk0 a hne) ^ p = 1
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact hu

#print axioms root

end GrossCrossings.Directional.LensCone59
