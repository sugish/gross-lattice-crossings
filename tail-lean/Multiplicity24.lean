import GrossProjection24

/-!
# Integer multiplicities in the four different scales
Each row is one integer even if several Dirichlet functions share a zero.
The two varying phases are those of 5 and 3. The phase of 25 is fixed by 5.
-/

noncomputable section
namespace Multiplicity24
open GrossTail24 GrossSeries24 DirichletCharacter
open scoped BigOperators
open Classical

def point (t : ℝ) : ℂ := 1/2 + (t : ℂ) * Complex.I
def phase (d : ℕ) (t : ℝ) := Complex.exp ((t:ℂ) * (Real.log d : ℂ) * Complex.I)
def row : Fin 4 → ZMod 24 := ![13,17,19,23]

theorem rows (j : Fin 4) : row j = 13 ∨ row j = 17 ∨ row j = 19 ∨ row j = 23 := by
  fin_cases j <;> simp [row]

def multiplicity (χ : Char24) (t : ℝ) : ℤ :=
  analyticOrderNatAt (entireL χ) (point t)
def sign (χ : Char24) (a : ZMod 24) : ℤ := if χ a = 1 then 1 else -1
def m (t : ℝ) (i : Fin 4) : ℤ :=
  ∑ χ : Char24, sign χ (row i) * multiplicity χ t

@[simp] theorem re_point (t : ℝ) : (point t).re = 1 / 2 := by simp [point]
@[simp] theorem im_point (t : ℝ) : (point t).im = t := by simp [point]
theorem point_ne (t : ℝ) : point t ≠ 0 := by
  intro h
  have := re_point t
  simp [h] at this

theorem sign_eval (χ : Char24) (i : Fin 4) :
    (sign χ (row i) : ℂ) = χ (row i) := by
  have u := classes _ (rows i)
  have hs : χ (row i) ^ 2 = 1 := by
    rw [pow_two, ← map_mul]
    have hh := ZMod.inv_mul_of_unit (row i) u.1
    rw [u.2] at hh
    rw [hh, map_one]
  rcases sq_eq_one_iff.mp hs with h | h <;> norm_num [sign, h]

theorem coeff_row (i : Fin 4) (t : ℝ) :
    coeff (row i) (point t) = -(m t i : ℂ) / 8 := by
  rw [coeff, (classes _ (rows i)).2, show Nat.totient 24 = 8 by decide]
  simp only [m, multiplicity, Int.cast_sum, Int.cast_mul, sign_eval, Int.cast_natCast,
    mul_neg, Finset.sum_neg_distrib, Nat.cast_ofNat]
  ring

theorem scale_phase (d : ℕ) (hd : 0 < d) (t : ℝ) :
    Complex.exp (point t * (Real.log d : ℂ)) = (Real.sqrt d : ℂ) * phase d t := by
  have hs : Real.exp (Real.log d / 2) = Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [← hs, phase, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_ofNat, point]
  congr 1
  ring

theorem phase25 (t : ℝ) : phase 25 t = phase 5 t ^ 2 := by
  unfold phase
  rw [pow_two, ← Complex.exp_add]
  have hh : Real.log (↑(25 : ℕ)) = Real.log (↑(5 : ℕ)) + Real.log (↑(5 : ℕ)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hh, Complex.ofReal_add]
  congr 1
  ring

def amplitude (t : ℝ) : ℂ :=
  (Real.sqrt 3 : ℂ) * (m t 0 : ℂ) * phase 3 t + (m t 1 : ℂ) +
  (Real.sqrt 5 : ℂ) * (m t 2 : ℂ) * phase 5 t + 5 * (m t 3 : ℂ) * phase 5 t ^ 2

theorem identity (t : ℝ) :
    four coeff (point t) = -(amplitude t) / (8 * point t) := by
  have hr := coeff_row 0 t
  have hs := coeff_row 1 t
  have hu := coeff_row 2 t
  have hv := coeff_row 3 t
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr hs hu hv
  have H : phase 1 t = 1 := by simp [phase]
  have H25 : Real.sqrt (↑(25 : ℕ)) = 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    norm_num
  rw [four,hr,hs,hu,hv]
  unfold scale amplitude
  rw [scale_phase 3 (by decide), scale_phase 1 (by decide), scale_phase 5 (by decide),
      scale_phase 25 (by decide), H25, phase25, H]
  norm_num
  ring

theorem vanishing (t : ℝ) :
    four coeff (point t) = 0 ↔ amplitude t = 0 := by
  rw [identity, div_eq_zero_iff]
  simp [point_ne]

theorem theta_of_amplitude {t : ℝ} (h : amplitude t ≠ 0) :
    sSup (Complex.re '' unequal) = 1/2 := by
  apply GrossTail24.theta
  exact ⟨point t, GrossProjection24.projection (by rw [re_point]; norm_num)
    (by rw [re_point]; norm_num) ((vanishing t).not.mpr h)⟩

end Multiplicity24
end
#print axioms Multiplicity24.identity
#print axioms Multiplicity24.theta_of_amplitude
