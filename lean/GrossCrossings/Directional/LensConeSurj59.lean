import GrossCrossings.Directional.LensConeDisk59
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Every scalar in a unit disk fiber is realized

A complex scalar is its radius times the pth power of a unit phase.
Rotating a representative by that phase leaves the projective base
fixed and realizes all its radial tensor coordinates simultaneously.
No continuous choice of phase is asserted.
-/

namespace GrossCrossings.Directional.LensCone59

open LensSphere31
open scoped ComplexConjugate

theorem scalar_phase (p : ℕ) [NeZero p] (η : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (‖η‖ : ℂ) * a ^ p = η := by
  by_cases hz : η = 0
  · subst η
    exact ⟨1, norm_one, by simp⟩
  have hr : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hr' : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let z := η / (‖η‖ : ℂ)
  let a := Complex.exp (Complex.log z / (p : ℂ))
  have ha : a ^ p = z := by
    unfold a
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp, Complex.exp_log (div_ne_zero hz hr')]
  refine ⟨a, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne p)).mp
    rw [← norm_pow, ha, one_pow]
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hr]
  · rw [ha]
    exact mul_div_cancel₀ η hr'

theorem realize (p : ℕ) [NeZero p] {n : ℕ} (η : ℂ) (hη : ‖η‖ ≤ 1) (x : S n) :
    ∃ y : S n, (∀ i j, y.val i * conj (y.val j) = x.val i * conj (x.val j)) ∧
      ∀ σ : Fin p → Fin n,
        radialCoord σ ⟨‖η‖, norm_nonneg _, hη⟩ y = η * ∏ i : Fin p, x.val (σ i) := by
  obtain ⟨a, ha, hp⟩ := scalar_phase p η
  let y : S n := ⟨a • x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, ha, mem_sphere_zero_iff_norm.mp x.property, one_mul])⟩
  refine ⟨y, ?_, ?_⟩
  · intro i j
    have hu : a * conj a = 1 := by rw [Complex.mul_conj', ha]; simp
    change (a * x.val i) * conj (a * x.val j) = _
    rw [map_mul, mul_mul_mul_comm, hu, one_mul]
  · intro σ
    change (‖η‖ : ℂ) * (∏ i : Fin p, (a * x.val (σ i))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← mul_assoc, hp]

#print axioms scalar_phase
#print axioms realize

end GrossCrossings.Directional.LensCone59
