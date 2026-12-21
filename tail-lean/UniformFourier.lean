import Mathlib

/-!
# Uniform interval means from a mean-square approximation

All interval estimates are uniform in their left endpoint. No linear
independence of frequencies is needed. Coincident frequencies must be
combined in the coefficient function before truncating.
-/

noncomputable section
namespace UniformFourier

open MeasureTheory Filter Set
open scoped ComplexConjugate

def wave (t u : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I * u)

@[simp] theorem norm_wave (t u : ℝ) : ‖wave t u‖ = 1 := by
  simp [wave, Complex.norm_exp]

@[simp] theorem wave_zero (u : ℝ) : wave 0 u = 1 := by simp [wave]

theorem wave_sub (t w u : ℝ) : wave t u * wave (-w) u = wave (t-w) u := by
  rw [wave, wave, wave, ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_neg]
  congr 1
  ring

theorem conj_wave (t u : ℝ) : conj (wave t u) = wave (-t) u := by
  simp [wave, ← Complex.exp_conj]

theorem integral_wave_le (U L t : ℝ) (hL : 0 < L) (ht : t ≠ 0) :
    ‖∫ u in Icc U (U+L), wave t u‖ ≤ 2 / |t| := by
  have hc : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  unfold wave
  rw [integral_exp_mul_complex hc, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg t)
  exact (norm_sub_le _ _).trans (by change ‖wave t (U+L)‖ + ‖wave t U‖ ≤ 2; simp; norm_num)

def poly (S : Finset ℝ) (b : ℝ → ℂ) (u : ℝ) := ∑ t ∈ S, b t * wave t u

theorem poly_cont (S : Finset ℝ) (b : ℝ → ℂ) : Continuous (poly S b) := by
  unfold poly wave
  fun_prop

def probe (f : ℝ → ℂ) (w U L : ℝ) :=
  ∫ u in Icc U (U+L), f u * wave (-w) u

def cost (S : Finset ℝ) (b : ℝ → ℂ) (w : ℝ) : ℝ :=
  ∑ t ∈ S, ‖b t‖ * (2 / |t - w|)


theorem probe_poly (S : Finset ℝ) (b : ℝ → ℂ) (w U L : ℝ) :
    probe (poly S b) w U L =
      ∑ t ∈ S, b t * ∫ u in Icc U (U+L), wave (t-w) u := by
  unfold probe poly
  simp_rw [Finset.sum_mul, mul_assoc, wave_sub]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro i hi
    exact (show Continuous (fun u => b i * wave (i-w) u) by unfold wave; fun_prop).integrableOn_Icc

theorem probe_poly_cost (S : Finset ℝ) (b : ℝ → ℂ) (w U L : ℝ) (hL : 0 < L) :
    ‖probe (poly S b) w U L - (if w ∈ S then b w * L else 0)‖ ≤ cost S b w := by
  classical
  rw [probe_poly, ← Finset.sum_ite_eq' S w (fun t => b t * (L : ℂ)), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  by_cases ht : t = w
  · subst t
    have hlen : volume.real (Icc U (U+L)) = L := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    simp [hlen, Complex.real_smul]
  · rw [ite_eq_right ht, sub_zero, norm_mul]
    exact mul_le_mul_of_nonneg_left (integral_wave_le _ _ _ hL (sub_ne_zero.mpr ht))
      (norm_nonneg _)

def energyCost (S : Finset ℝ) (b : ℝ → ℂ) :=
  ∑ w ∈ S, ‖b w‖ * cost S b w

theorem poly_energy (S : Finset ℝ) (b : ℝ → ℂ) (U L : ℝ) :
    ((∫ u in Icc U (U+L), ‖poly S b u‖^2 : ℝ) : ℂ) =
      ∑ w ∈ S, conj (b w) * probe (poly S b) w U L := by
  rw [← integral_complex_ofReal]
  have he (u : ℝ) : ((‖poly S b u‖^2 : ℝ) : ℂ) =
      ∑ w ∈ S, conj (b w) * (poly S b u * wave (-w) u) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    conv_lhs => rhs; unfold poly
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, conj_wave]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, probe]
  · intro i hi
    have hP := poly_cont S b
    exact (show Continuous (fun u => conj (b i) * (poly S b u * wave (-i) u)) by
      unfold wave
      fun_prop).integrableOn_Icc

theorem poly_energy_le (S : Finset ℝ) (b : ℝ → ℂ) (U L : ℝ) (hL : 0 < L) :
    (∫ u in Icc U (U+L), ‖poly S b u‖^2) ≤ (∑ w ∈ S, ‖b w‖^2) * L + energyCost S b := by
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    poly_energy, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (b t), mul_assoc, ← mul_sub,
    norm_mul, Complex.norm_conj]
  have H := probe_poly_cost S b t U L hL
  rw [ite_eq_left ht] at H
  exact mul_le_mul_of_nonneg_left H (norm_nonneg _)

/-- The modulus of a Fourier error is bounded by its root mean square.
Here the threshold formulation avoids introducing square roots of integrals. -/
theorem probe_approx {f g : ℝ → ℂ} {U L d : ℝ} (w : ℝ)
    (hL : 0 < L) (hd : 0 < d)
    (hf : IntegrableOn f (Icc U (U+L))) (hg : IntegrableOn g (Icc U (U+L)))
    (hr : IntegrableOn (fun u => ‖f u - g u‖^2) (Icc U (U+L)))
    (he : (∫ u in Icc U (U+L), ‖f u - g u‖^2) ≤ d^2 * L) :
    ‖probe f w U L - probe g w U L‖ ≤ d * L := by
  have hw : Continuous (fun u => wave (-w) u) := by unfold wave; fun_prop
  have H (z : ℝ → ℂ) (hz : IntegrableOn z (Icc U (U+L)) volume) :
      IntegrableOn (fun u => z u * wave (-w) u) (Icc U (U+L)) volume :=
    Integrable.mul_bdd (c := 1) hz hw.aestronglyMeasurable (by simp)
  have hlen : volume.real (Icc U (U+L)) = L := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  unfold probe
  rw [← integral_sub (H f hf) (H g hg)]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [← sub_mul, norm_mul, norm_wave, mul_one]
  have hD : Integrable (fun u => ‖f u - g u‖) (volume.restrict (Icc U (U+L))) :=
    (Integrable.sub hf hg).norm
  have hC : Integrable (fun _ : ℝ => d^2) (volume.restrict (Icc U (U+L))) :=
    (continuous_const (y := d^2)).integrableOn_Icc
  have h := integral_mono (hD.const_mul (2*d)) ((show Integrable _ _ from hr).add hC)
    (fun u => by change 2*d * ‖f u - g u‖ ≤ ‖f u - g u‖^2+d^2; nlinarith [sq_nonneg (d - ‖f u - g u‖)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hr hC, setIntegral_const, hlen, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  linarith

theorem error_integrable {Y : ℝ → ℝ} {P : ℝ → ℂ} {U L : ℝ}
    (hY : IntegrableOn Y (Icc U (U+L)))
    (h2 : IntegrableOn (fun u => Y u ^ 2) (Icc U (U+L)))
    (hP : Continuous P) :
    IntegrableOn (fun u => ‖(Y u : ℂ) - P u‖ ^ 2) (Icc U (U+L)) := by
  have hA : IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L)) :=
    (hP.norm.pow 2).integrableOn_Icc
  have hD : Integrable (fun u => (Y u : ℂ) - P u) (volume.restrict (Icc U (U+L))) :=
    Integrable.sub (Integrable.ofReal hY) hP.integrableOn_Icc
  have hm := hD.aestronglyMeasurable.norm
  refine Integrable.mono' ((Integrable.add h2 hA).const_mul 2)
    (by simp only [pow_two]; exact hm.mul hm)
      (Eventually.of_forall fun u => ?_)
  change ‖‖(Y u : ℂ) - P u‖ ^ 2‖ ≤ 2 * (Y u ^ 2 + ‖P u‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Y u : ℂ) (P u)) 2
  rw [Complex.norm_real, Real.norm_eq_abs] at H
  nlinarith [sq_nonneg (|Y u| - ‖P u‖), sq_abs (Y u)]

theorem energy_transfer {Y : ℝ → ℝ} {P : ℝ → ℂ} {U L T : ℝ}
    (hT : 0 < T)
    (hY : IntegrableOn Y (Icc U (U+L)))
    (h2 : IntegrableOn (fun u => Y u ^ 2) (Icc U (U+L)))
    (hP : Continuous P) :
    T * (∫ u in Icc U (U+L), Y u ^ 2) ≤
      (T+1) * (∫ u in Icc U (U+L), ‖P u‖^2) +
      (T+T^2) * (∫ u in Icc U (U+L), ‖(Y u : ℂ) - P u‖^2) := by
  have hA : IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L)) :=
    (hP.norm.pow 2).integrableOn_Icc
  have hD := error_integrable hY h2 hP
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.const_mul hA _) (Integrable.const_mul hD _)]
  refine integral_mono (Integrable.const_mul h2 _) ((Integrable.const_mul hA _).add
      (Integrable.const_mul hD _)) (fun u => ?_)
  change T * (Y u)^2 ≤ (T+1) * ‖P u‖^2 + (T+T^2) * ‖(Y u : ℂ) - P u‖^2
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (Y u : ℂ) (P u)) 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at H
  linarith [mul_le_mul_of_nonneg_left H hT.le, sq_nonneg (T*‖(Y u : ℂ) - P u‖ - ‖P u‖)]

/-- Uniform mean-square approximation at every requested precision. -/
def Approx (Y : ℝ → ℝ) (b : ℝ → ℂ) (u0 γ V : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ S : Finset ℝ,
    γ ∈ S ∧ 0 ∉ S ∧ (∑ t ∈ S, ‖b t‖^2) ≤ V ∧
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
      (∫ u in Icc U (U+L), ‖(Y u : ℂ) - poly S b u‖^2) / L ≤ η

theorem eventual_cost (C d : ℝ) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, C ≤ d * L := by
  filter_upwards [eventually_ge_atTop (C/d)] with L h
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp h

theorem probe_zero (Y : ℝ → ℝ) (U L : ℝ) :
    probe (fun u => (Y u : ℂ)) 0 U L =
      ((∫ u in Icc U (U+L), Y u : ℝ) : ℂ) := by
  simp [probe, integral_complex_ofReal]

theorem probe_exp (Y : ℝ → ℝ) (γ U L : ℝ) :
    probe (fun u => (Y u : ℂ)) γ U L =
      ∫ u in Icc U (U+L), (Y u : ℂ) * Complex.exp (-(γ*u : ℝ) * Complex.I) := by
  unfold probe wave
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change (Y u : ℂ) * Complex.exp (((-γ : ℝ) : ℂ) * Complex.I * u) =
    (Y u : ℂ) * Complex.exp (-(γ*u : ℝ) * Complex.I)
  apply congrArg ((Y u : ℂ) * ·)
  apply congrArg Complex.exp
  push_cast
  ring

set_option maxHeartbeats 1200000 in
/-- Transfer the vanishing mean, the second-moment upper bound, and
the selected Fourier coefficient to all sufficiently long windows at once. -/
theorem uniform_moments (Y : ℝ → ℝ) (b : ℝ → ℂ) (u0 γ V : ℝ)
    (hY : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn Y (Icc U (U+L)))
    (h2 : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => Y u ^ 2) (Icc U (U+L)))
    (hV : 0 ≤ V) (hap : Approx Y b u0 γ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
      |(∫ u in Icc U (U+L), Y u) / L| ≤ ε ∧
      (∫ u in Icc U (U+L), Y u^2) / L ≤ V + ε ∧
      ‖b γ‖ - ε ≤ ‖∫ u in Icc U (U+L), (Y u : ℂ) * Complex.exp (-(γ*u : ℝ) * Complex.I)‖ / L := by
  intro ε hε
  let T := (V+1) / ε
  have hT : 0 < T := by unfold T; positivity
  have hTε : T * ε = V+1 := div_mul_cancel₀ _ hε.ne'
  have hd : 0 < ε/2 := by positivity
  have ht : 0 < T + T^2 := by positivity
  obtain ⟨S,hγ,h0,hS,hA⟩ := hap (min ((ε/2)^2) (1/(2*(T+T^2)))) (by positivity)
  filter_upwards [hA, eventually_gt_atTop (0:ℝ),
    eventual_cost (cost S b 0) _ hd, eventual_cost (cost S b γ) _ hd,
    eventual_cost ((T+1) * energyCost S b) (1/2) (by norm_num)]
      with L hA hL hC0 hCγ hE
  intro U hU
  have hY' := hY U L hU hL
  have h2' := h2 U L hU hL
  have hP := poly_cont S b
  have he := (div_le_iff₀ hL).mp ((le_min_iff.mp (hA U hU)).1)
  have ha (w : ℝ) := probe_approx w hL hd hY'.ofReal hP.integrableOn_Icc
      (error_integrable hY' h2' hP) he
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, ← Real.norm_eq_abs, ← Complex.norm_real,
      ← probe_zero]
    have H := probe_poly_cost S b 0 U L hL
    rw [ite_eq_right h0, sub_zero] at H
    apply (norm_le_norm_sub_add _ (probe (poly S b) 0 U L)).trans
    exact (add_le_add (ha 0) (H.trans hC0)).trans (by linarith)
  · have hrem := (div_le_iff₀ hL).mp ((le_min_iff.mp (hA U hU)).2)
    rw [div_mul_eq_mul_div, one_mul] at hrem
    have hrem' := (le_div_iff₀ (show 0 < 2*(T+T^2) by positivity)).mp hrem
    have hp := (poly_energy_le S b U L hL).trans
      (add_le_add (mul_le_mul_of_nonneg_right hS hL.le) le_rfl)
    rw [div_le_iff₀ hL]
    apply le_of_mul_le_mul_left _ hT
    linarith only [energy_transfer hT hY' h2' hP, hrem', hE,
      mul_le_mul_of_nonneg_left hp (show 0 ≤ T+1 by positivity),
      congrArg (fun z : ℝ => z*L) hTε]
  · rw [le_div_iff₀ hL, ← probe_exp]
    have H := probe_poly_cost S b γ U L hL
    rw [ite_eq_left hγ] at H
    have hr := (norm_sub_norm_le (b γ * (L : ℂ)) (probe (poly S b) γ U L))
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL] at hr
    have hy := norm_sub_norm_le (probe (poly S b) γ U L) (probe (fun u => (Y u : ℂ)) γ U L)
    rw [norm_sub_rev] at hy
    have H1 := hr.trans (H.trans hCγ)
    have H2 := hy.trans (ha γ)
    linarith only [H1, H2]

#print axioms uniform_moments
end UniformFourier
end
