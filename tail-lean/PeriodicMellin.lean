import Main

/-!
# Mellin transforms of bounded Dirichlet coefficients

The input is the exponential generating identity only on the positive
real axis. Bounded coefficients give the required absolute summability
in the open half-plane Re s > 1.
-/

noncomputable section
namespace PeriodicMellin

theorem ofSeries (a : ℕ → ℂ) (f : ℝ → ℂ)
    (ha0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hf : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * (Real.exp (-(n:ℝ)*t) : ℂ)) (f t))
    (s : ℂ) (hs : 1 < s.re) :
    mellin f s = Complex.Gamma s * LSeries a s := by
  have H : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
    refine (Real.summable_one_div_nat_rpow.mpr hs).of_norm_bounded (fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (ha n) (by positivity)
  have hp (n : ℕ) : a n = 0 ∨ 0 < (n : ℝ) := by
    by_cases hn : n = 0
    · exact .inl (hn ▸ ha0)
    · exact .inr (by positivity)
  have h := hasSum_mellin (p := fun n : ℕ => (n : ℝ)) (s := s)
    hp (by linarith) hf H
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn,ha0]
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_natCast, mul_div_assoc]

theorem ofChar (χ : DirichletCharacter ℂ 24) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => χ n * (Real.exp (-(n:ℝ)*t) : ℂ)) (f t))
    (s : ℂ) (hs : 1 < s.re) :
    mellin f s = Complex.Gamma s * χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  have h0 : χ (0 : ZMod 24) = 0 := by
    apply χ.map_nonunit
    intro hu
    have h : (0 : ℕ) = 1 := congrArg ZMod.val (isUnit_zero_iff.mp hu)
    exact Nat.zero_ne_one h
  exact ofSeries (fun n => χ n) f (by simpa using h0)
    (fun n => χ.norm_le_one n) hf s hs

#print axioms ofSeries
#print axioms ofChar
end PeriodicMellin
end
