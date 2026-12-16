import GrossCrossings.Directional.OrderSimpleZero
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Lifting a simple zero of the integral order norm

Apply Hensel to the integral norm along one coordinate line. This step
uses the gradient of the norm itself, including at the prime two.
-/

namespace GrossCrossings.Directional.GrossBridge

open Matrix GrossModel OrderSubring

variable {l p : ℕ} [Fact l.Prime] {S : Subring H}

private theorem norm_of_nonzero_residue {b : ℤ} (hb : (b : ZMod l) ≠ 0) :
    ‖(b : ℤ_[l])‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
  intro h
  exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b l).mpr
    ((PadicInt.norm_int_lt_one_iff_dvd b).mp h))

open Polynomial in
/-- The correction is zero modulo the prime. The quadratic coefficient
may vanish, with no change to the simple-root condition. -/
theorem hensel_quadratic {a b : ℤ} (c : ℤ) (ha : (a : ZMod l) = 0)
    (hb : (b : ZMod l) ≠ 0) :
    ∃ z : ℤ_[l], ‖z‖ < 1 ∧ (a : ℤ_[l]) + z * b + z^2 * c = 0 := by
  let F : Polynomial ℤ := C a + C b * X + C c * X ^ 2
  have hval : F.aeval (0 : ℤ_[l]) = (a : ℤ_[l]) := by simp [F]
  have hder : F.derivative.aeval (0 : ℤ_[l]) = (b : ℤ_[l]) := by
    simp [F]
  have hn : ‖F.derivative.aeval (0 : ℤ_[l])‖ = 1 := by
    rw [hder, norm_of_nonzero_residue hb]
  have hlt : ‖F.aeval (0 : ℤ_[l])‖ < ‖F.derivative.aeval (0 : ℤ_[l])‖ ^ 2 := by
    rw [hn, one_pow, hval, PadicInt.norm_int_lt_one_iff_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a l).mp ha
  obtain ⟨z,hz,hd,_,_⟩ := hensels_lemma hlt
  rw [sub_zero, hn] at hd
  refine ⟨z,hd,?_⟩
  simpa [F, mul_comm] using hz

/-- A nonzero gradient entry gives a lift along its coordinate direction.
The lifted vector cannot vanish since its image under the trace matrix
is unchanged modulo the prime and has a unit entry. -/
theorem order_hensel (O : TraceBasis p S) (x : Four → ℤ) (i : Four)
    (ha : (orderNorm O.T x : ZMod l) = 0)
    (hb : ((O.T *ᵥ x) i : ZMod l) ≠ 0) :
    ∃ w : Four → ℚ_[l], w ≠ 0 ∧ w ⬝ᵥ (O.T.map (fun z => (z : ℚ_[l])) *ᵥ w) = 0 := by
  let e : Four → ℤ := Pi.single i 1
  obtain ⟨z,hz,hq⟩ := hensel_quadratic (orderNorm O.T e) ha hb
  let t : ℚ_[l] := z
  let B := O.T.map (fun u => (u : ℚ_[l]))
  let v (y : Four → ℤ) : Four → ℚ_[l] := fun j => (y j : ℚ_[l])
  have hcast (y : Four → ℤ) (j : Four) : (B *ᵥ v y) j = ((O.T *ᵥ y) j : ℚ_[l]) := by
    simp [B, v, Matrix.mulVec, dotProduct]
  have hpair (a b : Four → ℤ) :
      v a ⬝ᵥ (B *ᵥ v b) = ((a ⬝ᵥ (O.T *ᵥ b) : ℤ) : ℚ_[l]) := by
    simp [B, v, Matrix.mulVec, dotProduct]
  refine ⟨v x + t • v e, ?_, ?_⟩
  · intro hzero
    have h : (B *ᵥ (v x + t • v e)) i = 0 := by rw [hzero, mulVec_zero]; rfl
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcast, hcast] at h
    have hunit : ‖((O.T *ᵥ x) i : ℚ_[l])‖ = 1 := by
      simpa only [PadicInt.norm_def, PadicInt.coe_intCast] using norm_of_nonzero_residue hb
    have ht : ‖t‖ < 1 := hz
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul] at hunit
    exact (ne_of_lt ((mul_le_of_le_one_right (norm_nonneg t)
      (Padic.norm_int_le_one _)).trans_lt ht)) hunit
  · have hsym : x ⬝ᵥ (O.T *ᵥ e) = e ⬝ᵥ (O.T *ᵥ x) := by
      calc
        _ = x ⬝ᵥ (O.Tᵀ *ᵥ e) := by rw [order_symmetric O]
        _ = _ := by rw [dotProduct_transpose_mulVec, dotProduct_comm]
    have he : e ⬝ᵥ (O.T *ᵥ x) = (O.T *ᵥ x) i := by
      simp [e, single_dotProduct]
    have hqt : (orderNorm O.T x : ℚ_[l]) + t * (O.T *ᵥ x) i + t^2 * orderNorm O.T e = 0 := by
      simpa only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast,
        PadicInt.coe_zero] using congrArg (fun a : ℤ_[l] => (a : ℚ_[l])) hq
    change (v x + t • v e) ⬝ᵥ (B *ᵥ (v x + t • v e)) = 0
    simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hpair, hsym, he, ← orderNorm_double O x,
      ← orderNorm_double O e, Int.cast_mul, Int.cast_ofNat]
    linear_combination 2 * hqt

/-- The trace form is isotropic over every finite completion away from
the prime reduced discriminant, including the dyadic completion if p is odd. -/
theorem order_isotropic_padic (hp : p.Prime) (hl : l ≠ p) (O : TraceBasis p S) :
    ∃ w : Four → ℚ_[l], w ≠ 0 ∧ w ⬝ᵥ (O.T.map (fun z => (z : ℚ_[l])) *ᵥ w) = 0 := by
  obtain ⟨x,i,ha,hb⟩ := order_simple_zero hp hl O
  exact order_hensel O x i ha hb

end GrossCrossings.Directional.GrossBridge
