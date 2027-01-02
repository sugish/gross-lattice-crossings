import GrossCrossings.Directional.LensCluster46Asymptotics
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # The standardized uniform digit

This file computes both moments from finite sums. The characteristic
function is written as an arithmetic average so that the step from one
digit to an arbitrary number of digits is an exact finite identity.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCluster46

open Finset MeasureTheory ProbabilityTheory

variable {p h n : ℕ}

def scale (p : ℕ) := Real.sqrt (((p:ℝ)+1) / (12*((p:ℝ)-1)))

theorem scale_pos (hp : p.Prime) : 0 < scale p := by
  have hw : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold scale
  positivity

def digit (p j : ℕ) := ((j:ℝ)/((p:ℝ)-1) - 1/2) / scale p

private theorem sum_val (n : ℕ) :
    (∑ j ∈ range n, (j:ℝ)) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_sq_val (n : ℕ) :
    (∑ j ∈ range n, (j:ℝ)^2) = (n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem sum_digit (hp : p.Prime) : (∑ j ∈ range p, digit p j) = 0 := by
  have hw : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold digit
  rw [← sum_div, sum_sub_distrib, ← sum_div, sum_val, sum_const, card_range, nsmul_eq_mul]
  have ht : (p:ℝ)*(p-1)/2/(p-1) = p*(1/2:ℝ) := by field_simp
  rw [ht, sub_self, zero_div]

theorem sum_digit_sq (hp : p.Prime) : (∑ j ∈ range p, (digit p j)^2) = (p:ℝ) := by
  have hw : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hs : (scale p)^2 = ((p:ℝ)+1)/(12*(p-1)) := Real.sq_sqrt (by positivity)
  have he (j : ℕ) : (digit p j)^2 =
      ((j:ℝ)^2 / ((p:ℝ)-1)^2 - (j:ℝ)/((p:ℝ)-1) + 1/4) / (scale p)^2 := by
    rw [digit, div_pow, ← div_pow (j:ℝ) ((p:ℝ)-1) 2]
    ring
  simp_rw [he]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_sq_val, sum_val,
    sum_const, card_range, nsmul_eq_mul, hs]
  field_simp
  ring

def uniform (n : ℕ) [NeZero n] : Measure (Fin n) := (PMF.uniformOfFintype (Fin n)).toMeasure

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (uniform n) := by
  unfold uniform
  infer_instance

theorem uniform_integral (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    (∫ j, f j.val ∂uniform n) = (∑ j ∈ range n, f j) / n := by
  rw [uniform, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [div_eq_inv_mul]

theorem uniform_integral_complex (n : ℕ) [NeZero n] (f : ℕ → ℂ) :
    (∫ j, f j.val ∂uniform n) = (∑ j ∈ range n, f j) / n := by
  rw [uniform, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [div_eq_inv_mul]

def wave (t x : ℝ) := Complex.exp (Complex.I * ((t*x:ℝ):ℂ))

def fourier (n : ℕ) (f : ℕ → ℝ) (t : ℝ) := (∑ j ∈ range n, wave t (f j)) / (n:ℂ)

theorem char_uniform (n : ℕ) [NeZero n] (f : ℕ → ℝ) (t : ℝ) :
    charFun ((uniform n).map fun j => f j.val) t = fourier n f t := by
  rw [charFun_apply_real, integral_map (measurable_of_finite _).aemeasurable
    (by fun_prop)]
  simpa only [fourier, wave, Complex.ofReal_mul, mul_comm Complex.I] using
    uniform_integral_complex n (fun j => wave t (f j))

theorem digit_moments (hp : p.Prime) [NeZero p] :
    (∫ j, digit p j.val ∂uniform p) = 0 ∧ (∫ j, (digit p j.val)^2 ∂uniform p) = 1 := by
  rw [uniform_integral, uniform_integral p (fun j => (digit p j)^2),
    sum_digit hp, sum_digit_sq hp, zero_div, div_self (by exact_mod_cast hp.ne_zero)]
  exact ⟨rfl,rfl⟩

#print axioms digit_moments
#print axioms char_uniform

end GrossCrossings.Directional.LensCluster46
