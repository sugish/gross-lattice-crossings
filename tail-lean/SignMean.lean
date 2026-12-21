import Mathlib

/-!
# Uniform occurrence of both signs from a single Fourier coefficient

All moments are over windows in the logarithmic cutoff variable. The mean
and the second moment enter as upper bounds and the modulus of a Fourier
coefficient enters as a lower bound. There is no distributional assumption.
-/

open MeasureTheory Set Filter

namespace SignMean

variable {Y : ℝ → ℝ} {U L γ s c T V h ε δ u₀ : ℝ}

/-- A quadratic majorant that keeps the event strict even at a jump. -/
theorem pointwise {y : ℝ} (hs : s = 1 ∨ s = -1) (hc : 0 ≤ c) (hT : 0 < T) :
    T * (|y| + s * y - 2*c) ≤ y^2 + (if c < s*y then T^2 else 0) := by
  have eq : |y| = |s * y| := by rcases hs with rfl | rfl <;> simp
  have es : (s * y)^2 = y^2 := by rcases hs with rfl | rfl <;> ring
  rw [eq]
  split
  · rename_i h
    rw [abs_of_pos (hc.trans_lt h)]
    nlinarith [mul_nonneg hT.le hc, sq_nonneg (s*y-T)]
  · rename_i h
    have h1 : |s*y| + s*y - 2*c ≤ 0 := by
      rcases le_total 0 (s*y) with h' | h'
      · rw [abs_of_nonneg h']
        linarith
      · rw [abs_of_nonpos h']
        linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hT.le h1).trans (by positivity)

/-- Integrate the pointwise estimate over one window. -/
theorem window (hY : Measurable Y)
    (h2 : IntegrableOn (fun u => (Y u)^2) (Icc U (U+L)))
    (hL : 0 < L) (hs : s = 1 ∨ s = -1) (hc : 0 ≤ c) (hT : 0 < T) :
    T * ((∫ u in Icc U (U+L), |Y u|) + s * (∫ u in Icc U (U+L), Y u) - L * (2*c)) ≤
      (∫ u in Icc U (U+L), (Y u)^2) +
      volume.real (Icc U (U+L) ∩ {u | c < s * Y u}) * T^2 := by
  let J := Icc U (U+L)
  let A := {u | c < s * Y u}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.mul hY)
  have hy : Integrable Y (volume.restrict J) :=
    ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr h2).integrable (by norm_num)
  have hconst : Integrable (fun _ : ℝ => 2*c) (volume.restrict J) := integrable_const _
  have hi : Integrable (A.indicator (fun _ : ℝ => T^2)) (volume.restrict J) :=
    (integrable_const _).indicator hA
  have hp (u : ℝ) :
      T * (|Y u| + s * Y u - 2*c) ≤ (Y u)^2 + A.indicator (fun _ => T^2) u := by
    simpa only [A, indicator, mem_ofPred_eq] using pointwise (y := Y u) hs hc hT
  have hq : Integrable (fun u => (Y u)^2) (volume.restrict J) := h2
  have hi' := integral_mono (((hy.abs.add (hy.const_mul s)).sub hconst).const_mul T)
    (hq.add hi) hp
  rw [integral_const_mul, integral_sub' (hy.abs.add (hy.const_mul s)) hconst,
    integral_add' hy.abs (hy.const_mul s), integral_const_mul, integral_add' hq hi,
    setIntegral_indicator hA, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hi'
  have hJ : volume.real J = L := by
    unfold J
    rw [Real.volume_real_Icc_of_le (by linarith : U ≤ U+L)]
    ring
  rw [hJ] at hi'
  exact hi'

/-- A single coefficient controls the unsigned first moment. -/
theorem fourier_le (Y : ℝ → ℝ) (U L γ : ℝ) :
    ‖∫ u in Icc U (U+L), (Y u : ℂ) * Complex.exp (-(γ*u : ℝ) * Complex.I)‖ ≤
      ∫ u in Icc U (U+L), |Y u| := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [Complex.norm_exp]

/-- The arithmetic needed to turn the uniform moment estimates into a
finite-window lower bound with tolerance ε. -/
theorem frequency (hY : Measurable Y)
    (h2 : IntegrableOn (fun u => (Y u)^2) (Icc U (U+L)))
    (hL : 0 < L) (hs : s = 1 ∨ s = -1) (hc : 0 ≤ c) (hT : 0 < T)
    (hδ : V + ε + δ*T^2 < T * (h - 2*ε - 2*c))
    (hm : |(∫ u in Icc U (U+L), Y u) / L| ≤ ε)
    (hv : (∫ u in Icc U (U+L), (Y u)^2) / L ≤ V + ε)
    (hh : h - ε ≤ ‖∫ u in Icc U (U+L), (Y u : ℂ) *
      Complex.exp (-(γ*u : ℝ) * Complex.I)‖ / L) :
    δ * L < volume.real (Icc U (U+L) ∩ {u | c < s * Y u}) := by
  have hsign : -ε * L ≤ s * (∫ u in Icc U (U+L), Y u) := by
    have hl := (le_div_iff₀ hL).mp (abs_le.mp hm).1
    have hu := (div_le_iff₀ hL).mp (abs_le.mp hm).2
    rcases hs with rfl | rfl <;> linarith
  have hfirst := ((le_div_iff₀ hL).mp hh).trans (fourier_le Y U L γ)
  have hsecond := (div_le_iff₀ hL).mp hv
  have hwin := window hY h2 hL hs hc hT
  by_contra! hbad
  linarith only [hwin, hsecond, mul_le_mul_of_nonneg_right hbad (sq_nonneg T),
    mul_lt_mul_of_pos_right hδ hL, mul_le_mul_of_nonneg_left hfirst hT.le,
    mul_le_mul_of_nonneg_left hsign hT.le]

/-- Every sufficiently long window admits both signs on positive proportions.
The starting point can depend arbitrarily on the length, subject to u₀ ≤ U. -/
theorem uniform_signs (hY : Measurable Y)
    (h2 : ∀ U L : ℝ, u₀ ≤ U → 0 < L → IntegrableOn (fun u => (Y u)^2) (Icc U (U+L)))
    (M : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u₀ ≤ U →
       |(∫ u in Icc U (U+L), Y u) / L| ≤ ε ∧
       (∫ u in Icc U (U+L), (Y u)^2) / L ≤ V + ε ∧
       h - ε ≤ ‖∫ u in Icc U (U+L), (Y u : ℂ) * Complex.exp (-(γ*u : ℝ) * Complex.I)‖ / L)
    (hV : 0 < V) (hc : 0 < c) (hch : c < h/2) (_hd : 0 < δ)
    (hd' : δ < (h/2-c)^2 / V) :
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u₀ ≤ U →
      δ*L < volume.real (Icc U (U+L) ∩ {u | c < Y u}) ∧
      δ*L < volume.real (Icc U (U+L) ∩ {u | c < -Y u}) := by
  let T := V / (h/2-c)
  have hdif := sub_pos.mpr hch
  have hT : 0 < T := div_pos hV hdif
  have hmul : T * (h/2-c) = V := div_mul_cancel₀ _ hdif.ne'
  have he : δ * T^2 < V := by
    have e := mul_lt_mul_of_pos_right ((lt_div_iff₀ hV).mp hd') (sq_pos_of_pos hT)
    rw [← mul_pow, mul_comm (h/2-c), hmul] at e
    apply lt_of_mul_lt_mul_right _ hV.le
    linarith only [e]
  let ε := (V - δ * T^2) / (2 * (1 + 2 * T))
  have hε : 0 < ε := div_pos (sub_pos.mpr he) (by positivity)
  have eε : ε * (2 * (1 + 2 * T)) = V - δ * T^2 :=
    div_mul_cancel₀ _ (by positivity)
  have hδ : V + ε + δ*T^2 < T * (h - 2*ε - 2*c) := by
    linarith only [he, hmul, eε]
  filter_upwards [M ε hε, eventually_gt_atTop 0] with L hM hL
  intro U hU
  obtain ⟨hm,hv,hh⟩ := hM U hU
  have both := fun {s : ℝ} (hs : s = 1 ∨ s = -1) =>
    frequency hY (h2 U L hU hL) hL hs hc.le hT hδ hm hv hh
  constructor
  · simpa only [one_mul] using both (Or.inl rfl)
  · simpa only [neg_one_mul] using both (Or.inr rfl)

#print axioms uniform_signs

end SignMean
