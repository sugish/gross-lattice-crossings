import PrimeTransfer
import FourierWeights

/-!
# From explicit formula rows to the weighted four-row expansion

For each row there are exactly two analytic inputs, the approximation to
the normalized von Mangoldt sum and the smallness of its Abel integral.
No pointwise bound on the approximating Fourier sum is used. Removing the
varying factors takes a separate mean-square argument.
-/

noncomputable section
namespace WeightedExpansion

open Filter Topology PrimeTransfer UniformFourier

def Row (a d : ℕ) (P : ℝ → ℂ) : Prop :=
  Tendsto (fun u : ℝ =>
    ((Real.exp (-u/2) * psiDev a ((d:ℝ) * Real.exp u) : ℝ) : ℂ) - P u) atTop (𝓝 0) ∧
  Tendsto (fun u : ℝ => u * Real.exp (-u/2) *
    (∫ t in (2:ℝ)..((d:ℝ) * Real.exp u), psiDev a t / (t * Real.log t ^ 2))) atTop (𝓝 0)

private lemma cast_zero {f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun u => (f u : ℂ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp h

private lemma constant_zero :
    Tendsto (fun u : ℝ => u * Real.exp (-u/2) * (1 / (4 * Real.log 2)))
      atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u * Real.exp (-u/2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).congr' ?_
    filter_upwards with u
    rw [Real.rpow_one, show -(1/2:ℝ) * u = -u/2 by ring]
  simpa only [zero_mul] using h.mul_const (1 / (4 * Real.log 2))

theorem Row.scaled_limit {a d : ℕ} {P : ℝ → ℂ} (h : Row a d P) (hd : 0 < d) :
    Tendsto (fun u : ℝ =>
      ((u * Real.exp (-u/2) * psiModel a ((d:ℝ) * Real.exp u) : ℝ) : ℂ) -
      factor d u * P u) atTop (𝓝 0) := by
  have hf : Tendsto (factor (d:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using (factor_limit d).add_const 1
  have H := ((hf.mul h.1).add (cast_zero h.2)).add (cast_zero constant_zero)
  simp only [mul_zero, zero_add] at H
  refine H.congr' (Eventually.of_forall fun u => ?_)
  change _ = ((u * Real.exp (-u/2) * psiModel a ((d:ℝ) * Real.exp u) : ℝ) : ℂ) -
    factor d u * P u
  rw [psiModel, Real.log_mul (show (d:ℝ) ≠ 0 by positivity) (Real.exp_pos _).ne',
    Real.log_exp, add_comm (Real.log (d : ℝ)) u]
  simp only [factor, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  ring

/-- The original strict prime-count observable, with its lower endpoint,
logarithmic adjustment, and prime-power contributions included. -/
theorem transfer {A B C D : ℝ → ℂ} (hA : Row 13 3 A) (hB : Row 17 1 B)
    (hC : Row 19 5 C) (hD : Row 23 25 D) :
    Tendsto (fun u => (TailObservable.Y u : ℂ) - weighted A B C D u) atTop (𝓝 0) := by
  have h := (cast_zero observable).add
    ((((hA.scaled_limit (by decide)).add (hB.scaled_limit (by decide))).add
        (hC.scaled_limit (by decide))).add (hD.scaled_limit (by decide)))
  simp only [zero_add, Nat.cast_ofNat, Nat.cast_one, one_mul] at h
  refine h.congr' (Eventually.of_forall fun u => ?_)
  change _ = (TailObservable.Y u : ℂ) - weighted A B C D u
  simp only [model, weighted, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring

#print axioms Row.scaled_limit
#print axioms transfer

end WeightedExpansion
end
