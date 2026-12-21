import UniformFourier

/-!
# Passing from a complex approximant to a real observable

Asymptotically vanishing perturbations have vanishing mean square on
long windows, uniformly in the initial point. Only local integrability
is used on the initial compact interval.
-/

noncomputable section
namespace UniformFourier

open MeasureTheory Filter Set Topology

/-- The complex counterpart of Approx. -/
def CApprox (P : ℝ → ℂ) (b : ℝ → ℂ) (u0 γ V : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ S : Finset ℝ,
    γ ∈ S ∧ 0 ∉ S ∧ (∑ t ∈ S, ‖b t‖^2) ≤ V ∧
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
      (∫ u in Icc U (U+L), ‖P u - poly S b u‖^2) / L ≤ η

/-- A tail bounded by ε/2 and an integrable initial segment suffice. -/
theorem vanishing_means {u0 : ℝ} {f : ℝ → ℝ}
    (hf : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn f (Icc U (U+L)))
    (hn : ∀ u, 0 ≤ f u) (ht : Tendsto f atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
      (∫ u in Icc U (U+L), f u) / L ≤ ε := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he'))
  obtain ⟨T,hT,hT'⟩ := ((eventually_gt_atTop u0).and (eventually_ge_atTop M)).exists
  have ht' : ∀ u, T ≤ u → f u < ε/2 := fun u hu => hM u (hT'.trans hu)
  have hseg : IntegrableOn f (Icc u0 T) := by
    simpa using hf u0 (T-u0) le_rfl (sub_pos.mpr hT)
  let g := (Icc u0 T).indicator f
  have hg : Integrable g volume := hseg.integrable_indicator measurableSet_Icc
  have hgn (u : ℝ) : 0 ≤ g u := by
    by_cases hu : u ∈ Icc u0 T <;> simp [g,hu,hn]
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventual_cost (∫ u, g u) (ε/2) he'] with L hL hc
  intro U hU
  have hcst : IntegrableOn (fun _ => ε/2) (Icc U (U+L)) volume :=
    (continuous_const (y := ε/2)).integrableOn_Icc
  have hg' : IntegrableOn g (Icc U (U+L)) volume := hg.integrableOn
  have hle : (∫ u in Icc U (U+L), f u) ≤
      ∫ u in Icc U (U+L), g u + ε/2 := by
    refine setIntegral_mono_on (hf U L hU hL) (Integrable.add hg' hcst)
      measurableSet_Icc (fun u hu => ?_)
    change f u ≤ g u + ε/2
    by_cases hu' : u ≤ T
    · have hm : u ∈ Icc u0 T := ⟨hU.trans hu.1, hu'⟩
      simpa only [g, indicator_of_mem hm] using le_add_of_nonneg_right
        (a := f u) he'.le
    · exact (ht' u (le_of_not_ge hu')).le.trans (le_add_of_nonneg_left (hgn u))
  have hsub := setIntegral_le_integral (s := Icc U (U+L)) hg (Eventually.of_forall hgn)
  have hlen : volume.real (Icc U (U+L)) = L := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [integral_add hg' hcst, setIntegral_const, hlen, smul_eq_mul] at hle
  rw [div_le_iff₀ hL]
  linarith only [hle, hsub, hc]

theorem sqdiff_integrable {P Q : ℝ → ℂ} {U L : ℝ}
    (hP : IntegrableOn P (Icc U (U+L)))
    (hQ : IntegrableOn Q (Icc U (U+L)))
    (hP2 : IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L)))
    (hQ2 : IntegrableOn (fun u => ‖Q u‖^2) (Icc U (U+L))) :
    IntegrableOn (fun u => ‖P u - Q u‖^2) (Icc U (U+L)) := by
  have hD : Integrable (fun u => P u - Q u) (volume.restrict (Icc U (U+L))) :=
    Integrable.sub hP hQ
  have hm := hD.aestronglyMeasurable.norm
  refine Integrable.mono' ((Integrable.add hP2 hQ2).const_mul 2)
    (by simp only [pow_two]; exact hm.mul hm)
    (Eventually.of_forall fun u => ?_)
  change ‖‖P u - Q u‖ ^ 2‖ ≤ 2 * (‖P u‖ ^ 2 + ‖Q u‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (P u) (Q u)) 2
  nlinarith [sq_nonneg (‖P u‖ - ‖Q u‖)]

/-- Perturbation in the uniform mean-square seminorm. -/
theorem transfer_mean {Y : ℝ → ℝ} {P : ℝ → ℂ} {b : ℝ → ℂ} {u0 γ V : ℝ}
    (h : CApprox P b u0 γ V)
    (he : ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
      (∫ u in Icc U (U+L), ‖(Y u : ℂ) - P u‖^2) / L ≤ η)
    (hY : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn Y (Icc U (U+L)))
    (hY2 : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => Y u^2) (Icc U (U+L)))
    (hP : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn P (Icc U (U+L)))
    (hP2 : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L))) :
    Approx Y b u0 γ V := by
  intro η hη
  have hη' : 0 < η/4 := by positivity
  obtain ⟨S,hγ,h0,hS,hA⟩ := h (η/4) hη'
  refine ⟨S,hγ,h0,hS,?_⟩
  filter_upwards [hA,he (η/4) hη',eventually_gt_atTop (0:ℝ)] with L h1 h2 hL
  intro U hU
  have hY' : IntegrableOn (fun u => (Y u : ℂ)) (Icc U (U+L)) volume :=
    (hY U L hU hL).ofReal
  have hY2' : IntegrableOn (fun u => ‖(Y u : ℂ)‖^2) (Icc U (U+L)) volume := by
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact hY2 U L hU hL
  have hP' := hP U L hU hL
  have hP2' := hP2 U L hU hL
  have hQ := poly_cont S b
  have ha := sqdiff_integrable hY' hP' hY2' hP2'
  have hb := sqdiff_integrable hP' hQ.integrableOn_Icc hP2' (hQ.norm.pow 2).integrableOn_Icc
  have hc := error_integrable (hY U L hU hL) (hY2 U L hU hL) hQ
  have hh := integral_mono hc ((Integrable.add ha hb).const_mul 2) (fun u => by
    change ‖(Y u : ℂ) - poly S b u‖^2 ≤
      2 * (‖(Y u : ℂ) - P u‖^2 + ‖P u - poly S b u‖^2)
    have htr : ‖(Y u : ℂ) - poly S b u‖ ≤ ‖(Y u : ℂ) - P u‖ + ‖P u - poly S b u‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le ((Y u : ℂ) - P u) (P u - poly S b u)
    have H := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖(Y u : ℂ) - P u‖ - ‖P u - poly S b u‖)])
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add ha hb] at hh
  rw [div_le_iff₀ hL]
  linarith only [hh,(div_le_iff₀ hL).mp (h1 U hU),(div_le_iff₀ hL).mp (h2 U hU)]

/-- A pointwise o(1) difference suffices. -/
theorem transfer {Y : ℝ → ℝ} {P : ℝ → ℂ} {b : ℝ → ℂ} {u0 γ V : ℝ}
    (h : CApprox P b u0 γ V)
    (herr : Tendsto (fun u => (Y u : ℂ) - P u) atTop (𝓝 0))
    (hY : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn Y (Icc U (U+L)))
    (hY2 : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => Y u^2) (Icc U (U+L)))
    (hP : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn P (Icc U (U+L)))
    (hP2 : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L))) :
    Approx Y b u0 γ V := by
  refine transfer_mean h ?_ hY hY2 hP hP2
  intro η hη
  refine vanishing_means ?_ (fun _ => sq_nonneg _) ?_ hη
  · intro U L hU hL
    refine sqdiff_integrable (hY U L hU hL).ofReal (hP U L hU hL) ?_ (hP2 U L hU hL)
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hY2 U L hU hL
  · simpa using herr.norm.pow 2

#print axioms transfer
end UniformFourier
end
