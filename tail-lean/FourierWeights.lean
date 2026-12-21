import FourierPerturb

/-!
# Four varying factors in the prime-counting expansion

The four factors converge to one. This suffices for a mean-square
replacement if each row has bounded mean square on long windows. No
pointwise growth bound on an individual Fourier sum is needed.
-/
noncomputable section
namespace UniformFourier

open MeasureTheory Filter Set Topology

def total (A B C D : ℝ → ℂ) (u : ℝ) := A u + B u + C u + D u

def factor (d u : ℝ) : ℂ := ((u / (u + Real.log d) : ℝ) : ℂ)

def weighted (A B C D : ℝ → ℂ) (u : ℝ) :=
  factor 3 u * A u + factor 1 u * B u + factor 5 u * C u + factor 25 u * D u

def BoundedMean (P : ℝ → ℂ) (u0 : ℝ) : Prop :=
  (∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn P (Icc U (U+L))) ∧
  (∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L))) ∧
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
    (∫ u in Icc U (U+L), ‖P u‖^2) / L ≤ M

/-- A nonnegative dominating function whose mean is bounded. -/
structure Majorant (F : ℝ → ℝ) (u0 : ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ F u
  loc : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn F (Icc U (U+L))
  bound : ∃ M : ℝ, 0 < M ∧ ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
    (∫ u in Icc U (U+L), F u) ≤ M * L

theorem BoundedMean.sq {P : ℝ → ℂ} {u0 : ℝ} (h : BoundedMean P u0) :
    Majorant (fun u => ‖P u‖^2) u0 := by
  obtain ⟨M,hM,hL⟩ := h.2.2
  refine ⟨fun _ => sq_nonneg _, h.2.1,M,hM,?_⟩
  filter_upwards [hL, eventually_gt_atTop (0 : ℝ)] with L hL hp
  exact fun U hU => (div_le_iff₀ hp).mp (hL U hU)

theorem Majorant.one (u0 : ℝ) : Majorant (fun _ => 1) u0 := by
  refine ⟨fun _ => zero_le_one, fun _ _ _ _ => continuous_const.integrableOn_Icc,
    1, one_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hp
  intro U hU
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  linarith

theorem Majorant.add {F G : ℝ → ℝ} {u0 : ℝ} (hf : Majorant F u0) (hg : Majorant G u0) :
    Majorant (fun u => F u + G u) u0 := by
  obtain ⟨M,hM,hf'⟩ := hf.bound
  obtain ⟨N,hN,hg'⟩ := hg.bound
  refine ⟨fun u => add_nonneg (hf.nonneg u) (hg.nonneg u), fun U L hU hL =>
    Integrable.add (hf.loc U L hU hL) (hg.loc U L hU hL), M+N, add_pos hM hN, ?_⟩
  filter_upwards [hf',hg',eventually_gt_atTop (0:ℝ)] with L h1 h2 hL
  intro U hU
  rw [integral_add (hf.loc U L hU hL) (hg.loc U L hU hL), add_mul]
  exact add_le_add (h1 U hU) (h2 U hU)

/-- A relative error with a bounded-mean majorant has vanishing means,
uniformly in the start of the averaging interval. -/
theorem Majorant.vanish {F f : ℝ → ℝ} {u0 : ℝ} (hF : Majorant F u0)
    (hf : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn f (Icc U (U+L)))
    (hn : ∀ u, 0 ≤ f u) (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ u : ℝ in atTop, f u ≤ δ * F u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, u0 ≤ U →
      (∫ u in Icc U (U+L), f u) / L ≤ ε := by
  obtain ⟨M,hM,hb⟩ := hF.bound
  let δ := (ε/2)/M
  have hd : 0 < δ := by unfold δ; positivity
  have hM' : δ*M = ε/2 := div_mul_cancel₀ _ hM.ne'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht δ hd)
  obtain ⟨T,hT,hT'⟩ := ((eventually_gt_atTop u0).and (eventually_ge_atTop N)).exists
  have hseg : IntegrableOn f (Icc u0 T) := by
    simpa using hf u0 (T-u0) le_rfl (sub_pos.mpr hT)
  let g := (Icc u0 T).indicator f
  have hg : Integrable g volume := hseg.integrable_indicator measurableSet_Icc
  have hgn (u : ℝ) : 0 ≤ g u := by
    by_cases hu : u ∈ Icc u0 T <;> simp [g,hu,hn]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb,
    eventual_cost (∫ u, g u) (ε/2) (by positivity)] with L hL hb hc
  intro U hU
  have hcst : IntegrableOn (fun u => δ * F u) (Icc U (U+L)) volume :=
    Integrable.const_mul (hF.loc U L hU hL) δ
  have hg' : IntegrableOn g (Icc U (U+L)) volume := hg.integrableOn
  have hle : (∫ u in Icc U (U+L), f u) ≤
      ∫ u in Icc U (U+L), g u + δ * F u := by
    refine setIntegral_mono_on (hf U L hU hL) (Integrable.add hg' hcst)
      measurableSet_Icc (fun u hu => ?_)
    change f u ≤ g u + δ * F u
    by_cases hu' : u ≤ T
    · have hm : u ∈ Icc u0 T := ⟨hU.trans hu.1, hu'⟩
      simpa only [g, indicator_of_mem hm] using le_add_of_nonneg_right
        (a := f u) (mul_nonneg hd.le (hF.nonneg u))
    · exact (hN u (hT'.trans (le_of_not_ge hu'))).trans (le_add_of_nonneg_left (hgn u))
  have hsub := setIntegral_le_integral (s := Icc U (U+L)) hg (Eventually.of_forall hgn)
  rw [integral_add hg' hcst, integral_const_mul] at hle
  rw [div_le_iff₀ hL]
  have hs := mul_le_mul_of_nonneg_left (hb U hU) hd.le
  rw [← mul_assoc, hM'] at hs
  linarith only [hle, hsub, hc, hs]

theorem factor_limit (d : ℝ) :
    Tendsto (fun u => factor d u - 1) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => u + Real.log d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hr : Tendsto (fun u : ℝ => u / (u + Real.log d) - 1) atTop (𝓝 0) := by
    have H : Tendsto (fun u : ℝ => -Real.log d / (u + Real.log d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    apply H.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with u hu
    have hz : u + Real.log d ≠ 0 := ne_of_gt hu
    field_simp
    ring
  simpa [factor, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr

lemma square_add (x y : ℂ) : ‖x+y‖^2 ≤ 2 * (‖x‖^2+‖y‖^2) := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]

theorem add_energy {P Q : ℝ → ℂ} {U L : ℝ}
    (hP : IntegrableOn P (Icc U (U+L)))
    (hQ : IntegrableOn Q (Icc U (U+L)))
    (hP2 : IntegrableOn (fun u => ‖P u‖^2) (Icc U (U+L)))
    (hQ2 : IntegrableOn (fun u => ‖Q u‖^2) (Icc U (U+L))) :
    IntegrableOn (fun u => ‖P u + Q u‖^2) (Icc U (U+L)) := by
  have hD : Integrable (fun u => P u + Q u) (volume.restrict (Icc U (U+L))) :=
    Integrable.add hP hQ
  have hm := hD.aestronglyMeasurable.norm
  refine Integrable.mono' ((Integrable.add hP2 hQ2).const_mul 2)
    (by simp only [pow_two]; exact hm.mul hm)
    (Eventually.of_forall fun u => ?_)
  change ‖‖P u + Q u‖ ^ 2‖ ≤ 2 * (‖P u‖ ^ 2 + ‖Q u‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact square_add _ _

theorem BoundedMean.add {P Q : ℝ → ℂ} {u0 : ℝ} (hp : BoundedMean P u0)
    (hq : BoundedMean Q u0) : BoundedMean (fun u => P u + Q u) u0 := by
  have ha (U L : ℝ) (hU : u0 ≤ U) (hL : 0 < L) :=
    add_energy (hp.1 U L hU hL) (hq.1 U L hU hL) (hp.2.1 U L hU hL) (hq.2.1 U L hU hL)
  obtain ⟨M,hM,hb⟩ := (hp.sq.add hq.sq).bound
  refine ⟨fun U L hU hL => Integrable.add (hp.1 U L hU hL) (hq.1 U L hU hL), ha,
    2*M, by positivity, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0:ℝ)] with L hb hL
  intro U hU
  rw [div_le_iff₀ hL, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb U hU) (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  exact integral_mono (ha U L hU hL) (Integrable.const_mul ((hp.sq.add hq.sq).loc U L hU hL) 2)
    (fun u => square_add (P u) (Q u))

/-- Convenient entrance from estimates on all windows of length at least one. -/
theorem BoundedMean.of_le {P : ℝ → ℂ} {u0 : ℝ} (hu0 : 0 ≤ u0)
    (hp : ∀ U B : ℝ, 0 ≤ U → IntegrableOn P (Icc U B))
    (hp2 : ∀ U B : ℝ, 0 ≤ U → IntegrableOn (fun u => ‖P u‖^2) (Icc U B))
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ U L : ℝ, 0 ≤ U → 1 ≤ L →
      (∫ u in Icc U (U+L), ‖P u‖^2) / L ≤ M) : BoundedMean P u0 := by
  obtain ⟨M,hM,hb⟩ := hb
  refine ⟨fun U L hU _ => hp U _ (hu0.trans hU), fun U L hU _ => hp2 U _ (hu0.trans hU),
    M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  exact fun U hU => hb U L (hu0.trans hU) hL

theorem five_bound (r x y z w : ℂ) :
    ‖r + ((x + y) + (z + w))‖^2 ≤ 2 * ‖r‖^2 +
      8 * (‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2) := by
  linarith only [square_add r ((x+y)+(z+w)), square_add (x+y) (z+w), square_add x y,
    square_add z w]

theorem small_factor (d : ℝ) (A : ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ‖(factor d u - 1) * A u‖^2 ≤ δ * ‖A u‖^2 := by
  have ht : Tendsto (fun u => ‖factor d u - 1‖ ^ 2) atTop (𝓝 0) := by
    simpa using (factor_limit d).norm.pow 2
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with u hu
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right hu.le (sq_nonneg _)

theorem four_error {Y : ℝ → ℝ} {A B C D : ℝ → ℂ}
    (hr : Tendsto (fun u => (Y u : ℂ) - weighted A B C D u) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u in atTop, ‖(Y u : ℂ) - total A B C D u‖^2 ≤
      δ * (1 + ‖A u‖^2 + ‖B u‖^2 + ‖C u‖^2 + ‖D u‖^2) := by
  have hd : 0 < δ/8 := by positivity
  have hr' : Tendsto (fun u => ‖(Y u : ℂ) - weighted A B C D u‖^2) atTop (𝓝 0) := by
    simpa using hr.norm.pow 2
  filter_upwards [hr'.eventually (gt_mem_nhds (show 0 < δ/2 by positivity)),
    small_factor 3 A hd, small_factor 1 B hd, small_factor 5 C hd, small_factor 25 D hd]
    with u hu ha hb hc hd'
  have hi : (Y u : ℂ) - total A B C D u =
      (Y u : ℂ) - weighted A B C D u +
        (((factor 3 u - 1) * A u + (factor 1 u - 1) * B u) +
        ((factor 5 u - 1) * C u + (factor 25 u - 1) * D u)) := by
    unfold total weighted
    ring
  rw [hi]
  refine (five_bound _ _ _ _ _).trans ?_
  change ‖(Y u : ℂ) - weighted A B C D u‖^2 < δ/2 at hu
  linarith only [hu,ha,hb,hc,hd']

/-- The actual four scales are 3, 1, 5 and 25. The error relative to
the weighted sum tends to zero pointwise, while the replacement of all
weights by one is justified only in mean square. -/
theorem transfer_four {Y : ℝ → ℝ} {A B C D : ℝ → ℂ} {b : ℝ → ℂ} {u0 γ V : ℝ}
    (h : CApprox (total A B C D) b u0 γ V)
    (hR : Tendsto (fun u => (Y u : ℂ) - weighted A B C D u) atTop (𝓝 0))
    (hY : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn Y (Icc U (U+L)))
    (hY2 : ∀ U L : ℝ, u0 ≤ U → 0 < L → IntegrableOn (fun u => Y u^2) (Icc U (U+L)))
    (hA : BoundedMean A u0) (hB : BoundedMean B u0)
    (hC : BoundedMean C u0) (hD : BoundedMean D u0) :
    Approx Y b u0 γ V := by
  have hP : BoundedMean (total A B C D) u0 := ((hA.add hB).add hC).add hD
  refine transfer_mean h ?_ hY hY2 hP.1 hP.2.1
  intro η hη
  have hF := ((((Majorant.one u0).add hA.sq).add hB.sq).add hC.sq).add hD.sq
  refine hF.vanish ?_ (fun _ => sq_nonneg _) (four_error hR) hη
  intro U L hU hL
  refine sqdiff_integrable (hY U L hU hL).ofReal (hP.1 U L hU hL) ?_ (hP.2.1 U L hU hL)
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hY2 U L hU hL

#print axioms transfer_four
#print axioms BoundedMean.of_le
end UniformFourier
end
