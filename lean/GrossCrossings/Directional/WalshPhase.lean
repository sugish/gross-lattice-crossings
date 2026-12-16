import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Walsh bounds for a linear phase

The sign block is a finite product of uniform two-point spaces, written
as the uniform average over all assignments. The exponent of each sign
is an arbitrary natural number. Smallness of the phases is needed only
for the estimates, and no restriction on total degree is imposed.
-/

namespace GrossCrossings.Directional.Walsh

open Finset Real
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sign (z : Bool) : ℝ := if z then 1 else -1

def monomial (m : ι → ℕ) (z : ι → Bool) : ℂ :=
  ∏ i, (sign (z i) : ℂ) ^ m i

def phase (u : ι → ℝ) (z : ι → Bool) : ℂ :=
  Complex.exp ((↑(∑ i, u i * sign (z i)) : ℂ) * Complex.I)

def average (f : (ι → Bool) → ℂ) : ℂ :=
  (∑ z, f z) / 2 ^ Fintype.card ι

def factor (x : ℝ) (n : ℕ) : ℂ :=
  if Even n then (Real.cos x : ℂ) else (Real.sin x : ℂ) * Complex.I

private theorem two_signs (x : ℝ) (n : ℕ) :
    (∑ z : Bool, (sign z : ℂ)^n * Complex.exp (↑(x * sign z) * Complex.I)) / 2 =
      factor x n := by
  rw [Fintype.sum_bool]
  simp only [sign,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg_one,
    Complex.ofReal_one,Complex.ofReal_neg,one_pow,one_mul]
  rw [Complex.exp_ofReal_mul_I,← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  rcases Nat.even_or_odd n with h|h
  · rw [factor,if_pos h,h.neg_one_pow]; ring
  · have hn : ¬Even n := by
      rintro ⟨k,hk⟩
      obtain ⟨j,hj⟩ := h
      omega
    rw [factor,if_neg hn,h.neg_one_pow]; ring

/-- Each odd exponent replaces exactly one cosine by i times a sine. -/
theorem factorization (u : ι → ℝ) (m : ι → ℕ) :
    average (fun z => monomial m z * phase u z) = ∏ i, factor (u i) (m i) := by
  let f (i : ι) (z : Bool) :=
    (sign z : ℂ)^(m i) * Complex.exp (↑(u i * sign z) * Complex.I)
  have h (z : ι → Bool) : monomial m z * phase u z = ∏ i, f i (z i) := by
    simp only [f,monomial,phase,Complex.ofReal_sum,Finset.sum_mul,
      Complex.exp_sum,Finset.prod_mul_distrib]
  unfold average
  simp_rw [h]
  rw [← Fintype.prod_sum f,← Finset.card_univ,← Finset.prod_const,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun i _ => two_signs (u i) (m i))

private theorem norm_factor_le {x : ℝ} (hx : |x| ≤ π/4) (n : ℕ) :
    ‖factor x n‖ ≤ |Real.cos x| := by
  unfold factor
  split
  · exact (Complex.norm_real _).le.trans_eq (Real.norm_eq_abs _)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply sq_le_sq.mp
  have ho := abs_le.mp hx
  have hc : 0 ≤ Real.cos (2*x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  rw [Real.cos_two_mul] at hc
  linarith only [hc,Real.sin_sq_add_cos_sq x]

theorem cosine_bound {u : ι → ℝ} (hu : ∀ i, |u i| ≤ π/4) (m : ι → ℕ) :
    ‖average (fun z => monomial m z * phase u z)‖ ≤ ∏ i, |Real.cos (u i)| := by
  rw [factorization,norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_factor_le (hu i) _)

private theorem cos_exp {x : ℝ} (hx : |x| ≤ π/4) :
    |Real.cos x| ≤ Real.exp (-(2/π^2) * x^2) := by
  have hh := abs_le.mp hx
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  rw [abs_of_nonneg hc]
  apply le_trans (Real.cos_le_one_sub_mul_cos_sq (by linarith [Real.pi_pos] : |x| ≤ π))
  linarith only [Real.add_one_le_exp (-(2/π^2)*x^2)]

/-- An explicit degree-independent bound in terms of the sum of squares. -/
theorem gaussian_bound {u : ι → ℝ} (hu : ∀ i, |u i| ≤ π/4) (m : ι → ℕ) :
    ‖average (fun z => monomial m z * phase u z)‖ ≤
      Real.exp (-(2/π^2) * ∑ i, u i^2) := by
  apply (cosine_bound hu m).trans
  rw [Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => cos_exp (hu i))

variable {J : Type*}

def polynomial (s : Finset J) (c : J → ℂ) (m : J → ι → ℕ) (z : ι → Bool) : ℂ :=
  ∑ j ∈ s, c j * monomial (m j) z

omit [DecidableEq ι] in
private theorem monomial_add (m n : ι → ℕ) (z : ι → Bool) :
    monomial (m+n) z = monomial m z * monomial n z := by
  simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

private theorem norm_average_sum_le (s : Finset J) (c : J → ℂ) (f : J → (ι → Bool) → ℂ) :
    ‖average (fun z => ∑ j ∈ s, c j*f j z)‖ ≤ ∑ j ∈ s, ‖c j‖*‖average (f j)‖ := by
  have h : average (fun z => ∑ j ∈ s, c j*f j z) = ∑ j ∈ s, c j*average (f j) := by
    simp only [average]
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum,div_eq_mul_inv,mul_assoc]
  rw [h]
  simpa only [norm_mul] using norm_sum_le s (fun j => c j * average (f j))

private theorem power_aux {u : ι → ℝ} (hu : ∀ i, |u i| ≤ π/4)
    (s : Finset J) (c : J → ℂ) (m : J → ι → ℕ) (n : ℕ) (m₀ : ι → ℕ) :
    ‖average (fun z => monomial m₀ z * polynomial s c m z ^ n * phase u z)‖ ≤
      (∑ j ∈ s, ‖c j‖)^n * Real.exp (-(2/π^2) * ∑ i, u i^2) := by
  induction n generalizing m₀ with
  | zero => simpa only [pow_zero,mul_one,one_mul] using gaussian_bound hu m₀
  | succ n ih =>
    let f (j : J) (z : ι → Bool) :=
      monomial (m₀ + m j) z * polynomial s c m z ^ n * phase u z
    have he (z : ι → Bool) :
        monomial m₀ z * polynomial s c m z ^ (n+1) * phase u z = ∑ j ∈ s, c j * f j z := by
      rw [pow_succ,← mul_assoc]
      nth_rw 2 [polynomial]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [monomial_add]
      ring
    simp_rw [he]
    apply (norm_average_sum_le s c f).trans
    calc
      _ ≤ ∑ j ∈ s, ‖c j‖ * ((∑ r ∈ s, ‖c r‖)^n * Real.exp (-(2/π^2) * ∑ i, u i^2)) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih (m₀+m j)) (norm_nonneg _))
      _ = _ := by rw [← Finset.sum_mul,pow_succ]; ring

/-- Each power in a Taylor polynomial retains the same Gaussian factor.
Repeated monomials in the supplied expansion are allowed. -/
theorem polynomial_power_bound {u : ι → ℝ} (hu : ∀ i, |u i| ≤ π/4)
    (s : Finset J) (c : J → ℂ) (m : J → ι → ℕ) (n : ℕ) :
    ‖average (fun z => polynomial s c m z ^ n * phase u z)‖ ≤
      (∑ j ∈ s, ‖c j‖)^n * Real.exp (-(2/π^2) * ∑ i, u i^2) := by
  simpa [monomial] using power_aux hu s c m n 0

end
end GrossCrossings.Directional.Walsh
