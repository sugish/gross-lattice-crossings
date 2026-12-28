import GrossCrossings.Directional.ReturnDomain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Determinant completion and the three normalized diagonal cofactors

The input r has cube equal to the prescribed determinant. The last
diagonal entry l is unrestricted until we impose the determinant.
These identities hold before passing to the small-window limit.
-/

namespace GrossCrossings.Directional.ReturnDomain

noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def unitFrame (s L : ℝ) (w : Space) : Mat :=
  !![1+s*w.2.1, Real.sqrt s*w.1 0, Real.sqrt s*w.1 1;
     Real.sqrt s*w.1 0, 1+s*w.2.2, Real.sqrt s*w.1 2;
     Real.sqrt s*w.1 1, Real.sqrt s*w.1 2, L]

def frame (s r l : ℝ) (w : Space) : Mat := r • unitFrame s (l/r) w

def minor (s : ℝ) (w : Space) : ℝ :=
  (1+s*w.2.1)*(1+s*w.2.2) - s*(w.1 0)^2

def numerator (s : ℝ) (w : Space) : ℝ :=
  (1+s*w.2.1)*(w.1 2)^2 + (1+s*w.2.2)*(w.1 1)^2 -
    2 * Real.sqrt s * w.1 0 * w.1 1 * w.1 2 -
    w.2.1 - w.2.2 + (w.1 0)^2 - s*w.2.1*w.2.2

def correction (s : ℝ) (w : Space) : ℝ := numerator s w / minor s w

def coefficient (i : Fin 3) (s : ℝ) (w : Space) : ℝ :=
  ![w.2.2 + (1+s*w.2.2)*correction s w - (w.1 2)^2,
    w.2.1 + (1+s*w.2.1)*correction s w - (w.1 1)^2,
    w.2.1 + w.2.2 - (w.1 0)^2 + s*w.2.1*w.2.2] i

def diagonal (i : Fin 3) (s r l : ℝ) (w : Space) : ℝ :=
  (frame s r l w).adjugate i i / r^2

variable {s r l L : ℝ} {w : Space}

theorem det_identity (hs : 0 ≤ s) (L : ℝ) (w : Space) :
    (unitFrame s L w).det - 1 = minor s w * (L-1) - s * numerator s w := by
  simp only [unitFrame, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, minor, numerator]
  linear_combination
    (-(1+s*w.2.1)*(w.1 2)^2 - (w.1 0)^2*L +
      2 * Real.sqrt s * w.1 0 * w.1 1 * w.1 2 -
      (w.1 1)^2*(1+s*w.2.2)) * Real.sq_sqrt hs

theorem completion_iff (hs : 0 ≤ s) (hr : r ≠ 0) (hm : minor s w ≠ 0) :
    (frame s r l w).det = r^3 ↔ l/r = 1 + s * correction s w := by
  rw [frame, Matrix.det_smul, Fintype.card_fin, mul_eq_left₀ (pow_ne_zero 3 hr),
    ← sub_eq_zero, det_identity hs, sub_eq_zero, correction]
  rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hm, mul_comm (minor s w)]

theorem diagonal_eq (hs : 0 ≤ s) (hr : r ≠ 0) (hm : minor s w ≠ 0)
    (hd : (frame s r l w).det = r^3) (i : Fin 3) :
    diagonal i s r l w = 1 + s * coefficient i s w := by
  have hc := (completion_iff hs hr hm).mp hd
  rw [diagonal, frame, Matrix.adjugate_smul, Matrix.smul_apply, smul_eq_mul,
    Fintype.card_fin, show 3 - 1 = (2 : ℕ) by decide,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hr), hc]
  have hsq (t : ℝ) : Real.sqrt s * t * (Real.sqrt s * t) = s * t^2 := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hs, sq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
    subst i <;> simp only [unitFrame, Matrix.adjugate_fin_three, Matrix.of_apply,
      Matrix.cons_val, coefficient, hsq] <;> ring

end
end GrossCrossings.Directional.ReturnDomain
