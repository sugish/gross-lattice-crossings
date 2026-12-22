import GrossCrossings.Directional.SignFiberClipped

/-!
# Relative accuracy at the boundary z = 2

An absolute error is negligible at the edge if its size times r√r is
little-o of the fiber weight. The second lemma checks this criterion
for exponential error and a sufficiently large weight. The index of
the sequence is independent of both m and r to allow subsequences.
-/

namespace GrossCrossings.Directional.SignFiberEdgeRate

open Real Filter Topology SignFiberClipped
open scoped Real

variable {r m : ℕ → ℕ} {Q ε E : ℕ → ℝ}

/-- Pass from an absolute error to a signed relative error on the edge scale. -/
theorem relative_error
    (hlower : ∀ {j : ℕ}, 3 < j →
      6 / (π * ((j : ℝ) - 3) * √(j : ℝ)) ≤ (j : ℝ) / ((j : ℝ) - 3) - K j 2)
    (hr : Tendsto r atTop atTop)
    (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hE : ∀ᶠ n in atTop, |E n| ≤ ε n)
    (hsmall : Tendsto (fun n => ε n * (r n : ℝ) * √(r n : ℝ) / Q n) atTop (𝓝 0)) :
    Tendsto (fun n => E n /
      (Q n * ((r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2))) atTop (𝓝 0) := by
  have hu := hsmall.const_mul (π / 6)
  rw [mul_zero] at hu
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hu
  filter_upwards [hr.eventually_ge_atTop 4, hQ, hE] with n hn hq he
  have hr' : (3 : ℝ) < r n := by exact_mod_cast (show 3 < r n by omega)
  have hd : 0 < (r n : ℝ) - 3 := by linarith
  have hr₀ : 0 < (r n : ℝ) := by linarith
  have hε : 0 ≤ ε n := (abs_nonneg _).trans he
  have hl := hlower (j := r n) (by omega)
  have ht : 0 < (r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2 :=
    lt_of_lt_of_le (by positivity) hl
  simp only [Function.comp_apply, abs_div, abs_of_pos (mul_pos hq ht)]
  calc
    _ ≤ ε n / (Q n * (6 / (π * ((r n : ℝ) - 3) * √(r n : ℝ)))) := by gcongr
    _ = π / 6 * (ε n * ((r n : ℝ) - 3) * √(r n : ℝ) / Q n) := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- A sufficient condition that also permits a vanishing fiber weight. -/
theorem small_of_exp {c : ℝ} (hm : Tendsto m atTop atTop)
    (hrm : ∀ᶠ n in atTop, r n ≤ m n) (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (hε₀ : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε : ∀ᶠ n in atTop, ε n ≤ exp (-c * (m n : ℝ))) :
    Tendsto (fun n => ε n * (r n : ℝ) * √(r n : ℝ) / Q n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => c / 2 * (m n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hm)
  have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).div_const
    ((c / 2) ^ 2)
  rw [zero_div] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hQ, hε₀] with n hq he
    have hq₀ := (exp_pos _).trans_le hq
    positivity
  filter_upwards [hm.eventually_ge_atTop 1, hrm, hQ, hε₀, hε] with n hn hr hq he₀ he
  have hm' : (1 : ℝ) ≤ m n := by exact_mod_cast hn
  have hr' : (r n : ℝ) ≤ m n := by exact_mod_cast hr
  have hs : √(r n : ℝ) ≤ m n := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  simp only [Function.comp_apply]
  calc
    _ ≤ exp (-c * (m n : ℝ)) * (m n : ℝ) * (m n : ℝ) / exp (-c * (m n : ℝ) / 2) := by
      gcongr
    _ = (m n : ℝ) ^ 2 * exp (-(c / 2 * (m n : ℝ))) := by
      rw [show -(c / 2 * (m n : ℝ)) = -c * (m n : ℝ) - (-c * (m n : ℝ) / 2) by ring,
        Real.exp_sub]
      ring
    _ = _ := by field_simp

/-- Combine the two estimates for an exponential absolute error. -/
theorem relative_error_of_exp {c : ℝ}
    (hlower : ∀ {j : ℕ}, 3 < j →
      6 / (π * ((j : ℝ) - 3) * √(j : ℝ)) ≤ (j : ℝ) / ((j : ℝ) - 3) - K j 2)
    (hr : Tendsto r atTop atTop) (hm : Tendsto m atTop atTop)
    (hrm : ∀ᶠ n in atTop, r n ≤ m n) (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (hE : ∀ᶠ n in atTop, |E n| ≤ ε n)
    (hε : ∀ᶠ n in atTop, ε n ≤ exp (-c * (m n : ℝ))) :
    Tendsto (fun n => E n /
      (Q n * ((r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2))) atTop (𝓝 0) :=
  relative_error hlower hr (hQ.mono fun _ h => (exp_pos _).trans_le h) hE
    (small_of_exp hm hrm hc hQ (hE.mono fun _ h => (abs_nonneg _).trans h) hε)

end GrossCrossings.Directional.SignFiberEdgeRate
