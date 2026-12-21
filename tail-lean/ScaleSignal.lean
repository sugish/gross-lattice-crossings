import ExplicitInput

/-!
# From the character average of zeros to a Fourier signal

The coefficient contains the minus sign of the explicit formula. All
occurrences of one frequency are combined with their multiplicities.
The calculation works for any finite set of ordinates.
-/
noncomputable section
namespace ExplicitInput

open Multiplicity24 GrossTail24 GrossSeries24 UniformFourier

theorem exp_scale (d : ℕ) (hd : 1 ≤ d) (u t : ℝ) :
    (Real.exp (-u/2) : ℂ) * Complex.exp (point t * (Real.log ((d:ℝ) * Real.exp u) : ℂ)) =
      Complex.exp (point t * (Real.log d : ℂ)) * wave t u := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [Real.log_mul hd' (Real.exp_pos u).ne', Real.log_exp, Complex.ofReal_exp, UniformFourier.wave,
      ← Complex.exp_add, ← Complex.exp_add]
  unfold point
  push_cast
  congr 1
  ring

theorem ave_single (a d : ℕ) (hd : 1 ≤ d) (u t : ℝ) :
    -(Real.exp (-u/2) : ℂ) * ave a (fun χ => term χ ((d:ℝ) * Real.exp u) (point t)) =
      CoeffBin.part (a : ZMod 24) d t * wave t u := by
  unfold ave CoeffBin.part scale coeff
  rw [show Nat.totient 24 = 8 by decide]
  simp only [Nat.cast_ofNat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  unfold term
  let m := (analyticOrderNatAt (entireL χ) (point t) : ℂ)
  let k := -(8:ℂ)⁻¹ * χ (a : ZMod 24)⁻¹ * m / point t
  calc
    _ = k * ((Real.exp (-u/2) : ℂ) *
        Complex.exp (point t * (Real.log ((d:ℝ) * Real.exp u) : ℂ))) := by
      unfold k m
      ring
    _ = _ := by
      rw [exp_scale d hd]
      unfold k m
      ring

theorem ave_poly (S : Finset ℝ) (a d : ℕ) (hd : 1 ≤ d) (u : ℝ) :
    -(Real.exp (-u/2) : ℂ) * ave a (fun χ =>
      ∑ t ∈ S, term χ ((d:ℝ) * Real.exp u) (point t)) =
      poly S (CoeffBin.part (a : ZMod 24) d) u := by
  unfold poly
  simp_rw [← ave_single a d hd u]
  unfold ave
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem ave_zero (a d : ℕ) (hd : 1 ≤ d) (u : ℝ) :
    -(Real.exp (-u/2) : ℂ) * ave a (fun χ =>
      ∑ t ∈ Spectrum.F (Real.exp u), term χ ((d:ℝ) * Real.exp u) (point t)) =
      MovingSeries.signal Spectrum.F (CoeffBin.part (a : ZMod 24) d) u :=
  ave_poly _ a d hd u

#print axioms ave_zero
end ExplicitInput
end
