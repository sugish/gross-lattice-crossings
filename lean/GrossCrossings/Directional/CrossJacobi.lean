import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring

open ZMod

namespace GrossCrossings.Directional.CrossJacobi

/-!
# The signed difference of two Jacobi grids

For coprime positive odd moduli q and d the difference a/q − b/d has
numerator a*d − b*q over q*d. No unit condition on a or b is needed.
-/

variable {q d : ℕ}

def sign (q d : ℕ) : ℤ := jacobiSym d q * jacobiSym (-(q : ℤ)) d

theorem sign_sq (h : q.Coprime d) : sign q d ^ 2 = 1 := by
  have h₁ : (d : ℤ).gcd q = 1 := by rw [Int.gcd_natCast_natCast]; exact h.symm
  have h₂ : (-(q : ℤ)).gcd d = 1 := by
    rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact h.symm
  rw [sign, mul_pow, jacobiSym.sq_one h₁, jacobiSym.sq_one h₂, one_mul]

theorem sign_cases (h : q.Coprime d) : sign q d = 1 ∨ sign q d = -1 :=
  sq_eq_one_iff.mp (sign_sq h)

/-- This also covers zero values of the symbols and nonsquarefree moduli. -/
theorem difference (hq : Odd q) (hd : Odd d) (h : q.Coprime d) (a b : ℤ) :
    jacobiSym a q * jacobiSym b d =
      sign q d * jacobiSym (a*d - b*q) (q*d) := by
  have h₁ : jacobiSym (a*d - b*q) q = jacobiSym a q * jacobiSym d q := by
    rw [← jacobiSym.mul_left]
    exact jacobiSym.mod_left' (Int.sub_mul_emod_self_right (a*d) b q)
  have h₂ : jacobiSym (a*d - b*q) d = jacobiSym b d * jacobiSym (-↑q) d := by
    rw [← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    rw [show a*(d : ℤ)-b*q = b*(-(q : ℤ))+a*d by ring, Int.add_mul_emod_self_right]
  rw [jacobiSym.mul_right' _ hq.pos.ne' hd.pos.ne', h₁, h₂]
  calc
    _ = jacobiSym a q * jacobiSym b d * sign q d ^ 2 := by rw [sign_sq h, mul_one]
    _ = _ := by unfold sign; ring

noncomputable section

/-- The sign in the second coordinate corresponds to subtracting b/d. -/
def gridEquiv (h : q.Coprime d) : ZMod q × ZMod d ≃ ZMod (q*d) :=
  let u := ((ZMod.isUnit_iff_coprime d q).mpr h.symm).unit
  let v := ((ZMod.isUnit_iff_coprime q d).mpr h).unit
  (Equiv.prodCongr u.mulLeft (v.mulLeft.trans (Equiv.neg _))).trans
    (ZMod.chineseRemainder h).toEquiv.symm

theorem grid_apply (h : q.Coprime d) (a b : ℤ) :
    gridEquiv h (a,b) = ((a*d - b*q : ℤ) : ZMod (q*d)) := by
  apply (ZMod.chineseRemainder h).toEquiv.injective
  unfold gridEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  change _ = (ZMod.chineseRemainder h) ((a*d - b*q : ℤ) : ZMod (q*d))
  rw [map_intCast]
  apply Prod.ext
  · change ((ZMod.isUnit_iff_coprime d q).mpr h.symm).unit.val * (a : ZMod q) =
      ((a*d - b*q : ℤ) : ZMod q)
    rw [IsUnit.unit_spec, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, natCast_self, mul_zero, sub_zero, mul_comm]
  · change -(((ZMod.isUnit_iff_coprime q d).mpr h).unit.val * (b : ZMod d)) =
      ((a*d - b*q : ℤ) : ZMod d)
    rw [IsUnit.unit_spec, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, natCast_self, mul_zero, zero_sub, mul_comm]

theorem grid_values [NeZero q] [NeZero d] (h : q.Coprime d) (x : ZMod q × ZMod d) :
    gridEquiv h x = (((x.1.val : ℤ)*d - (x.2.val : ℤ)*q : ℤ) : ZMod (q*d)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Prod.mk.eta] using
    grid_apply h (x.1.val : ℤ) (x.2.val : ℤ)

/-- Reindex the two grids for an arbitrary kernel on residues. -/
theorem grid_sum [NeZero q] [NeZero d] (hq : Odd q) (hd : Odd d) (h : q.Coprime d)
    {R : Type*} [Ring R] (K : ZMod (q*d) → R) :
    (∑ x : ZMod q × ZMod d, ((jacobiSym x.1.val q * jacobiSym x.2.val d : ℤ) : R) *
      K (((x.1.val : ℤ)*d - (x.2.val : ℤ)*q : ℤ) : ZMod (q*d))) =
    (sign q d : R) * ∑ u : ZMod (q*d), (jacobiSym u.val (q*d) : R) * K u := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (gridEquiv h) _ _ fun x => ?_
  have hj : jacobiSym ((x.1.val : ℤ)*d - (x.2.val : ℤ)*q) (q*d) =
      jacobiSym (gridEquiv h x).val (q*d) := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff _ _ (q*d)).mp
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← grid_values h x]
  rw [difference hq hd h, hj, ← grid_values h x, Int.cast_mul, mul_assoc]

end

end GrossCrossings.Directional.CrossJacobi
