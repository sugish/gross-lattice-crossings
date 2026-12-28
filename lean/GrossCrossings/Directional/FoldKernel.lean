import GrossCrossings.Directional.ReturnEnergy
import Mathlib.Tactic.Ring

/-! Counting-measure Fourier bound with the two axes interchanged.
Both signs are included by allowing any unit multiplier. There is no
primality or squarefree condition on the positive modulus. -/

noncomputable section
namespace GrossCrossings.Directional.FoldKernel
open Finset

abbrev Grid (q : ℕ) := ZMod q × ZMod q

variable {q : ℕ} [NeZero q]

/-- The two coordinates used for a determinant and an integral half norm. -/
def coordinate (D : (ZMod q)ˣ) (m : ZMod q) : Grid q :=
  (D, m * (↑D⁻¹ : ZMod q))

def kernel (s : (ZMod q)ˣ) (x y : Grid q) : ℂ :=
  ZMod.stdAddChar ((↑s : ZMod q) * (x.2*y.1 + x.1*y.2))

theorem at_coordinate (s D E : (ZMod q)ˣ) (m n : ZMod q) :
    kernel s (coordinate D m) (coordinate E n) =
      ZMod.stdAddChar ((↑s : ZMod q) *
        (m * (↑E : ZMod q) * (↑D⁻¹ : ZMod q) + n * (↑D : ZMod q) * (↑E⁻¹ : ZMod q))) := by
  simp only [kernel, coordinate]
  congr 2
  ring

def transform (s : (ZMod q)ˣ) (a : Grid q → ℂ) (y : Grid q) : ℂ :=
  ∑ x, kernel s x y * a x

theorem split (s : (ZMod q)ˣ) (a : Grid q → ℂ) (y : Grid q) :
    transform s a y =
      ZMod.dft (fun u => ZMod.dft (fun v => a (u,v)) (-(↑s : ZMod q)*y.1))
        (-(↑s : ZMod q)*y.2) := by
  simp only [transform, kernel, Fintype.sum_prod_type, ZMod.dft_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [show (↑s : ZMod q)*(v*y.1+u*y.2) = -(u*(-(↑s : ZMod q)*y.2)) +
    -(v*(-(↑s : ZMod q)*y.1)) by ring, AddChar.map_add_eq_mul, mul_assoc]

private theorem scaled (s : (ZMod q)ˣ) (f : ZMod q → ℂ) :
    (∑ x, ‖ZMod.dft f (-(↑s : ZMod q)*x)‖^2) =
      (q : ℝ) * ∑ x, ‖f x‖^2 := by
  rw [← ReturnEnergy.parseval f]
  refine sum_bij' (fun x _ => -(↑s : ZMod q)*x) (fun y _ => -(↑s⁻¹ : ZMod q)*y)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _
    simp [← mul_assoc]
  · intro y _
    simp [← mul_assoc]

/-- Exact norm identity, in squared form. -/
theorem parseval (s : (ZMod q)ˣ) (a : Grid q → ℂ) :
    (∑ y, ‖transform s a y‖^2) = (q:ℝ)^2 * ∑ x, ‖a x‖^2 := by
  simp only [Fintype.sum_prod_type, split]
  simp_rw [scaled]
  rw [← mul_sum, sum_comm]
  simp_rw [scaled]
  rw [← mul_sum, sq, mul_assoc]

theorem norm_eq (s : (ZMod q)ˣ) (a : Grid q → ℂ) :
    Real.sqrt (∑ y, ‖transform s a y‖^2) =
      (q:ℝ) * Real.sqrt (∑ x, ‖a x‖^2) := by
  rw [parseval, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- The bilinear pairing uses no complex conjugate. Conjugation, if needed,
can be placed in the coefficients on the second side. -/
theorem bilinear (s : (ZMod q)ˣ) (a b : Grid q → ℂ) :
    ‖∑ y, transform s a y * b y‖ ≤
      (q:ℝ) * Real.sqrt (∑ x, ‖a x‖^2) * Real.sqrt (∑ y, ‖b y‖^2) := by
  rw [← norm_eq s a]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_mul_sq_le_sq_mul_sq univ (fun y => ‖transform s a y‖) (fun y => ‖b y‖)

end GrossCrossings.Directional.FoldKernel
