import LawAP

/-!
# From normalized prime character sums to relative prime densities

The finite sum identity holds for all prime cutoffs, including primes
dividing the modulus. A unit residue cannot contain such a prime.
-/

noncomputable section
namespace LowerLaw
open Filter Topology
open scoped Classical

private theorem sum_primes_unit {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ m, χ (u.val⁻¹) *
        (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, χ (p : ZMod m))) =
      (Fintype.card (ZMod m)ˣ : ℂ) *
        (((Finset.range (n+1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = u.val)).card : ℂ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
    nsmul_eq_mul, ZMod.card_units_eq_totient, mul_comm]
  simp only [eq_comm (a := u.val)]

private theorem normalized_unit {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ m, χ (u.val⁻¹) *
        ((Real.log n : ℂ) *
          (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, χ (p : ZMod m)) / (n:ℂ))) =
      ((Real.log n * (Fintype.card (ZMod m)ˣ : ℝ) *
        (((Finset.range (n+1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = u.val)).card : ℝ) /
        (n : ℝ) : ℝ) : ℂ) := by
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← mul_div_assoc, mul_left_comm _ (Real.log n : ℂ), ← Finset.sum_div]
  rw [← Finset.mul_sum, sum_primes_unit, mul_assoc]

theorem uniform_of_chars {m : ℕ} [NeZero m]
    (h : ∀ χ : DirichletCharacter ℂ m, Tendsto (fun n : ℕ => (Real.log n : ℂ) *
      (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, χ (p : ZMod m)) / (n:ℂ))
      atTop (𝓝 (if χ = 1 then (1:ℂ) else 0)))
    (hpi : Tendsto (fun n : ℕ => (Real.log n) * Nat.primeCounting n / n) atTop (𝓝 1)) :
    APUniform m := by
  intro u
  have hs := tendsto_finsetSum Finset.univ fun (χ : DirichletCharacter ℂ m) _ =>
    (h χ).const_mul (χ (u.val⁻¹))
  have hmain : (∑ χ : DirichletCharacter ℂ m, χ (u.val⁻¹) *
      (if χ = 1 then (1:ℂ) else 0)) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, mul_one, ZMod.inv_coe_unit, MulChar.one_apply_coe]
    · intro χ _ hχ
      rw [ite_eq_right hχ, mul_zero]
  rw [hmain] at hs
  simp_rw [normalized_unit] at hs
  have hr := (Complex.continuous_re.tendsto _).comp hs
  simp only [Function.comp_def, Complex.ofReal_re, Complex.one_re] at hr
  have hφ : (Fintype.card (ZMod m)ˣ : ℝ) ≠ 0 := by positivity
  have hden := hpi.const_mul (Fintype.card (ZMod m)ˣ : ℝ)
  rw [mul_one] at hden
  refine (hr.div hden hφ).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hlog := (Real.log_pos hn').ne'
  dsimp only [Pi.div_apply, apDensity]
  rw [← mul_div_assoc, mul_left_comm (Fintype.card (ZMod m)ˣ : ℝ) (Real.log n),
    div_div_div_cancel_right₀ hn0, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hlog hφ)]
  congr 1
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext p
  simp only [Finset.mem_filter]

end LowerLaw
end
#print axioms LowerLaw.uniform_of_chars
