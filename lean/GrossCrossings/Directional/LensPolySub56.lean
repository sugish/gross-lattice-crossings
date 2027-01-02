import GrossCrossings.Directional.LensPolyBase56

/-! # Total reduced-power substitution and its comparison polynomial

The inner indeterminate records the x exponent. The outer indeterminate
records the index of a power operation.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

def total (p Q k : ℕ) (F : Polynomial ℤ) : Polynomial (Polynomial (ZMod p)) :=
  ∑ n ∈ range Q, C (C (F.coeff n : ZMod p)) * (C X + C (X^p) * X)^n * (1+X)^(k-1-n)

def target (p k : ℕ) (F : Polynomial ℤ) : Polynomial (Polynomial (ZMod p)) :=
  (1 + C ((X+1)^(p-1)) * X)^k * C (F.map (Int.castRingHom (ZMod p)))

theorem coeff_one_add_C_mul_X_pow {R : Type} [CommSemiring R] (r : R) (k a : ℕ) :
    ((1 + C r * X)^k).coeff a = (k.choose a : R) * r^a := by
  rw [add_comm,add_pow,finsetSum_coeff,sum_eq_single a]
  · rw [one_pow,mul_one,mul_pow,← map_pow,← C_eq_natCast,coeff_mul_C,
      coeff_C_mul_X_pow,if_pos rfl,mul_comm]
  · intro i _ hi
    rw [one_pow,mul_one,mul_pow,← map_pow,← C_eq_natCast,coeff_mul_C,
      coeff_C_mul_X_pow,if_neg hi.symm,zero_mul]
  · intro ha
    have h : k < a := lt_of_not_ge (mt mem_range_succ_iff.mpr ha)
    simp [Nat.choose_eq_zero_of_lt h]

theorem target_coeff (p k a : ℕ) (F : Polynomial ℤ) :
    (target p k F).coeff a = C (k.choose a : ZMod p) * times p a F := by
  rw [target,coeff_mul_C,coeff_one_add_C_mul_X_pow,times,C_eq_natCast,← pow_mul,mul_assoc]

#print axioms target_coeff

end GrossCrossings.Directional.LensPoly56
