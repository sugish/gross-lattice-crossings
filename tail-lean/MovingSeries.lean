import BinTail
import UniformFourier

/-!
# From moving to fixed truncations

The cutoff family is locally finite and consistent under further truncation.
The initial segment before log R is accounted for explicitly. The result
is uniform in the beginning of every window with nonnegative left endpoint.
-/

noncomputable section
namespace MovingSeries

open Set Filter MeasureTheory UniformFourier

def Truncations (F : ℝ → Finset ℝ) : Prop :=
  ∀ r t : ℝ, 0 ≤ r → r ≤ t → (F t).filter (fun γ => |γ| ≤ r) = F r

def signal (F : ℝ → Finset ℝ) (b : ℝ → ℂ) (u : ℝ) : ℂ :=
  poly (F (Real.exp u)) b u

lemma wave_eq (t u : ℝ) : BinTail.wave t u = UniformFourier.wave t u := by
  unfold BinTail.wave UniformFourier.wave
  rw [mul_comm Complex.I (t:ℂ)]

lemma moving_integrable (s : Finset ℝ) (b : ℝ → ℂ) (U B : ℝ) :
    IntegrableOn (BinTail.moving s b) (Icc U B) := by
  unfold BinTail.moving
  refine integrable_finsetSum s (fun γ _ => ?_)
  have h : Continuous (fun u => b γ * BinTail.wave γ u) := by
    unfold BinTail.wave
    fun_prop
  have he : BinTail.component b γ =
      (Ici (Real.log |γ|)).indicator (fun u => b γ * BinTail.wave γ u) := by
    ext u
    simp only [BinTail.component, indicator, mem_Ici]
  rw [he]
  exact h.integrableOn_Icc.indicator measurableSet_Ici

lemma moving_square_integrable (s : Finset ℝ) (b : ℝ → ℂ) (U B : ℝ) :
    IntegrableOn (fun u => ‖BinTail.moving s b u‖^2) (Icc U B) := by
  have he : IntegrableOn (fun u => ((‖BinTail.moving s b u‖^2:ℝ):ℂ)) (Icc U B) := by
    simp_rw [BinTail.product_eq]
    exact integrable_finsetSum s (fun γ _ => integrable_finsetSum s
      (fun ν _ => BinTail.pair_integrable b γ ν U B))
  have hr := he.re
  change IntegrableOn (fun u => (((‖BinTail.moving s b u‖^2:ℝ):ℂ)).re) (Icc U B) at hr
  simpa only [Complex.ofReal_re] using hr

variable {F : ℝ → Finset ℝ}

lemma Truncations.subset (hF : Truncations F) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    F r ⊆ F t :=
  (hF r t hr hrt) ▸ Finset.filter_subset _ _

lemma on_window (hF : Truncations F) (b : ℝ → ℂ) (U B : ℝ) (hU : 0 ≤ U) :
    EqOn (BinTail.moving (F (Real.exp B)) b) (signal F b) (Icc U B) := by
  intro u hu
  rw [BinTail.moving_eq _ _ (hU.trans hu.1), hF _ _ (Real.exp_pos u).le (Real.exp_le_exp.mpr hu.2)]
  simp only [signal, poly, wave_eq]

theorem signal_integrable (hF : Truncations F) (b : ℝ → ℂ) (U B : ℝ) (hU : 0 ≤ U) :
    IntegrableOn (signal F b) (Icc U B) :=
  (moving_integrable _ _ U B).congr_fun (on_window hF b U B hU) measurableSet_Icc

theorem signal_square_integrable (hF : Truncations F) (b : ℝ → ℂ) (U B : ℝ) (hU : 0 ≤ U) :
    IntegrableOn (fun u => ‖signal F b u‖^2) (Icc U B) := by
  refine (moving_square_integrable (F (Real.exp B)) b U B).congr_fun ?_ measurableSet_Icc
  intro u hu
  simp only [on_window hF b U B hU hu]

lemma poly_norm (s : Finset ℝ) (b : ℝ → ℂ) (u : ℝ) :
    ‖poly s b u‖ ≤ ∑ γ ∈ s, ‖b γ‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp

lemma high_eq (hF : Truncations F) (b : ℝ → ℂ) {u B R : ℝ}
    (hu : 0 ≤ u) (huB : u ≤ B) (hR : 0 ≤ R) (h : R ≤ Real.exp u) :
    signal F b u - poly (F R) b u =
      BinTail.moving (F (Real.exp B) \ F R) b u := by
  rw [BinTail.moving_eq _ _ hu]
  have hset : (F (Real.exp B) \ F R).filter (fun γ => |γ| ≤ Real.exp u) =
      F (Real.exp u) \ F R := by
    have e := hF _ _ (Real.exp_pos u).le (Real.exp_le_exp.mpr huB)
    ext γ
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    have hγ := Finset.ext_iff.mp e γ
    rw [Finset.mem_filter] at hγ
    tauto
  rw [hset]
  simp only [wave_eq, signal, poly]
  exact (eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (hF.subset hR h))).symm

def early (F : ℝ → Finset ℝ) (b : ℝ → ℂ) (R : ℝ) : ℝ :=
  (2 * ∑ γ ∈ F R, ‖b γ‖)^2

lemma window_bound (hF : Truncations F) (b : ℝ → ℂ) {U B R : ℝ}
    (hU : 0 ≤ U) (hR : 0 < R) :
    (∫ u in Icc U B, ‖signal F b u - poly (F R) b u‖^2) ≤
      (∫ u in Icc U B, ‖BinTail.moving (F (Real.exp B) \ F R) b u‖^2) +
      (max (Real.log R) 0) * early F b R := by
  set T := F (Real.exp B) \ F R
  let g := (Iic (Real.log R)).indicator (fun _ : ℝ => early F b R)
  have hg : IntegrableOn g (Icc U B) :=
    (continuous_const.integrableOn_Icc.indicator measurableSet_Iic)
  have hm := moving_square_integrable T b U B
  have he : 0 ≤ early F b R := sq_nonneg _
  have herr : (∫ u in Icc U B, g u) ≤ (max (Real.log R) 0) * early F b R := by
    have hi : Icc U B ∩ Iic (Real.log R) = Icc U (min B (Real.log R)) := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff, and_assoc]
    unfold g
    rw [setIntegral_indicator measurableSet_Iic, hi, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ he
    exact max_le_max (by linarith [min_le_right B (Real.log R)]) le_rfl
  refine le_trans ?_ (add_le_add (le_refl _) herr)
  rw [← integral_add hm hg]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun _ => sq_nonneg _)
  · exact hm.add hg
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    by_cases h : R ≤ Real.exp u
    · rw [high_eq hF b (hU.trans hu.1) hu.2 hR.le h]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => he) _)
    · have hs := hF.subset (Real.exp_pos u).le (not_le.mp h).le
      have ht := (poly_norm (F (Real.exp u)) b u).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _))
      have hlg : u ∈ Iic (Real.log R) := (Real.le_log_iff_exp_le hR).mpr (not_le.mp h).le
      unfold g
      rw [indicator_of_mem hlg]
      refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add ht (poly_norm _ _ _)

theorem approx (hF : Truncations F) (b : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ r : ℝ, 0 ≤ r → ∀ n:ℤ,
      BinTail.mass (F r) b n ≤ C*Real.log (2+|(n:ℝ)|)/(1+|(n:ℝ)|))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, 0 ≤ U →
      (∫ u in Icc U (U+L), ‖signal F b u - poly (F R) b u‖ ^ 2) / L ≤ ε := by
  obtain ⟨R₀,hR₀,h⟩ := BinTail.log_tail hC (half_pos hε)
  refine ⟨R₀,hR₀,fun R hr => ?_⟩
  have hR := hR₀.trans_le hr
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((max (Real.log R) 0 * early F b R)/(ε/2))] with L hL hLe
  intro U hU
  have hp : 0 < L := by linarith
  set B := U+L
  set T := F (Real.exp B) \ F R
  have hs : ∀ γ ∈ T, R₀ < |γ| := by
    intro γ hγ
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hγ
    by_contra! hbad
    apply hout
    rcases le_total (Real.exp B) R with hBR | hBR
    · exact hF.subset (Real.exp_pos B).le hBR hin
    · rw [← hF _ _ hR.le hBR]
      exact Finset.mem_filter.mpr ⟨hin, hbad.trans hr⟩
  have hb (n : ℤ) : BinTail.mass T b n ≤ C*Real.log (2+|(n:ℝ)|)/(1+|(n:ℝ)|) := by
    refine le_trans ?_ (hmass _ (Real.exp_pos B).le n)
    unfold BinTail.mass
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ Finset.sdiff_subset) (fun _ _ _ => norm_nonneg _)
  have he := (div_lt_iff₀ hp).mp (h T b hs hb U L hL)
  have he' := (div_le_iff₀ (half_pos hε)).mp hLe
  rw [div_le_iff₀ hp]
  refine (window_bound hF b hU hR).trans ?_
  linarith


/-- One common square-sum bound for every finite truncation. -/
theorem energy (b : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ r : ℝ, 0 ≤ r → ∀ n:ℤ,
      BinTail.mass (F r) b n ≤ C*Real.log (2+|(n:ℝ)|)/(1+|(n:ℝ)|)) :
    ∃ V : ℝ, 0 < V ∧ ∀ r : ℝ, 0 ≤ r → (∑ γ ∈ F r, ‖b γ‖^2) ≤ V := by
  let A := BinTail.envelope C
  have hp : ∀ n, 0 ≤ A n := BinTail.envelope_nonneg C
  let D := ∑' n : ℤ, A n
  have hD : 0 ≤ D := tsum_nonneg hp
  refine ⟨D^2 + D + 1, by positivity, ?_⟩
  intro r hr
  set S := F r
  set T := S.image BinTail.slot
  have ht : ∀ γ ∈ S, BinTail.slot γ ∈ T := fun γ hγ => Finset.mem_image_of_mem _ hγ
  have ha : 0 ≤ ∑ n ∈ T, A n := Finset.sum_nonneg fun n _ => hp n
  have he : ∑ n ∈ T, A n ≤ D := (BinTail.envelope_sum C).sum_le_tsum T (fun n _ => hp n)
  rw [← Finset.sum_fiberwise_of_maps_to ht]
  refine le_trans ?_ (show (∑ n ∈ T, ((A n)^2 + A n)) ≤ D^2+D+1 from ?_)
  · refine Finset.sum_le_sum fun n _ => ?_
    have hm : 0 ≤ BinTail.mass S b n := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hu : BinTail.mass S b n ^4 ≤ A n ^3 :=
      BinTail.envelope_power hC (abs_nonneg _) hm (hmass r hr n)
    have ha' := hp n
    refine le_trans (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)) ?_
    change BinTail.mass S b n ^2 ≤ _
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hu, sq_nonneg (A n), sq_nonneg (A n ^ 2), pow_nonneg ha' 3]
  · rw [Finset.sum_add_distrib]
    have hq := Finset.sum_sq_le_sq_sum_of_nonneg (s := T) (f := A) (fun n _ => hp n)
    linarith [pow_le_pow_left₀ ha he 2]


/-- A common local second-moment bound for the moving truncations. -/
theorem signal_bound (hF : Truncations F) (b : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ r : ℝ, 0 ≤ r → ∀ n:ℤ,
      BinTail.mass (F r) b n ≤ C*Real.log (2+|(n:ℝ)|)/(1+|(n:ℝ)|)) :
    ∃ M : ℝ, 0 < M ∧ ∀ U L : ℝ, 0 ≤ U → 1 ≤ L →
      (∫ u in Icc U (U+L), ‖signal F b u‖ ^ 2) / L ≤ M := by
  let A := BinTail.envelope C
  have hp : ∀ n, 0 ≤ A n := BinTail.envelope_nonneg C
  let D := ∑' n : ℤ, A n
  have hD : 0 ≤ D := tsum_nonneg hp
  have hw := BinTail.W_nonneg
  refine ⟨2*D^2 + 2*D*BinTail.W + 1, by positivity, ?_⟩
  intro U L hU hL
  set r := Real.exp (U+L)
  set S := F r
  set T := S.image BinTail.slot
  have ht : ∀ γ ∈ S, BinTail.slot γ ∈ T := fun γ hγ => Finset.mem_image_of_mem _ hγ
  have ha : 0 ≤ ∑ n ∈ T, A n := Finset.sum_nonneg fun n _ => hp n
  have he : ∑ n ∈ T, A n ≤ D := (BinTail.envelope_sum C).sum_le_tsum T (fun n _ => hp n)
  have hb (n : ℤ) : BinTail.mass S b n ^4 ≤ A n ^3 :=
    BinTail.envelope_power hC (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hmass r (Real.exp_pos _).le n)
  have eq : (∫ u in Icc U (U+L), ‖signal F b u‖ ^ 2) =
      ∫ u in Icc U (U+L), ‖BinTail.moving S b u‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    exact congrArg (fun z : ℂ => ‖z‖ ^2) (on_window hF b U (U+L) hU hu).symm
  rw [eq]
  refine (BinTail.average_bound S b T ht A (fun n _ => hp n) (fun n _ => hb n) U hL).trans ?_
  linarith [pow_le_pow_left₀ ha he 2, mul_le_mul_of_nonneg_right he hw]

end MovingSeries

#print axioms MovingSeries.signal_integrable
#print axioms MovingSeries.signal_square_integrable
#print axioms MovingSeries.approx
#print axioms MovingSeries.energy
#print axioms MovingSeries.signal_bound
