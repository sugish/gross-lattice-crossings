import GrossCrossings.Directional.HaarMarkedSection

/-! # Surface disintegration into a pair and a square

All identities are for nonnegative Borel tests. Neither compact support
nor finite total mass is required.
-/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set HaarGroup HaarCone WindowBasis HaarFiber
open scoped ENNReal
noncomputable section

private def project (r : E 3 × E 3 × ℝ) := rescale (r.1,r.2.1) r.2.2
private def ambient : Measure (E 3 × E 3 × ℝ) :=
  volume.prod (volume.prod (volume.restrict (Ioc (0 : ℝ) 1)))

private theorem measurable_project : Measurable project :=
  measurable_rescale.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

private theorem integral_ambient {f : E 3 × E 3 × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂ambient) = ∫⁻ x, ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, f (x,y,t) := by
  rw [ambient, lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr (fun _ =>
    lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable)

private theorem project_preserving :
    MeasurePreserving project ((3 : ℝ≥0∞) • ambient) volume := by
  refine ⟨measurable_project, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_project hs, Measure.smul_apply, smul_eq_mul,
    ← lintegral_indicator_one (hs.preimage measurable_project),
    integral_ambient (measurable_one.indicator (hs.preimage measurable_project))]
  refine Eq.trans ?_ (HaarPairCone.scaled s hs)
  refine congrArg ((3 : ℝ≥0∞) * ·) (lintegral_congr fun x =>
    lintegral_congr fun y => lintegral_congr fun t => ?_)
  by_cases h : project (x,y,t) ∈ s
  · rw [indicator_of_mem (show (x,y,t) ∈ project ⁻¹' s from h)]
    exact (indicator_of_mem h (fun _ => (1 : ℝ≥0∞))).symm
  rw [indicator_of_notMem (show (x,y,t) ∉ project ⁻¹' s from h)]
  exact (indicator_of_notMem h (fun _ => (1 : ℝ≥0∞))).symm

theorem scaled_integral {f : Pair → ℝ≥0∞} (hf : Measurable f) :
    (3 : ℝ≥0∞) * (∫⁻ x, ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, f (rescale (x,y) t)) = ∫⁻ p, f p := by
  have hp := project_preserving.lintegral_comp hf
  rw [lintegral_smul_measure, smul_eq_mul,
    integral_ambient (f := fun r => f (project r)) (hf.comp measurable_project)] at hp
  exact hp

theorem cone_integral {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    (3 : ℝ≥0∞) * (∫⁻ A, onCone f A) = ∫⁻ p, avg f p := by
  rw [triple (measurable_onCone hf)]
  refine Eq.trans ?_ (scaled_integral (measurable_avg hf))
  refine congrArg ((3 : ℝ≥0∞) * ·) (lintegral_congr_ae ?_)
  filter_upwards [HaarTorus.ae_first 3] with x hx
  exact lintegral_congr_ae ((ae_minor x hx).mono fun _ h => section_integral hf h)

def test (f : Pair × Mark → ℝ≥0∞) : Frame 3 → ℝ≥0∞ :=
  box.indicator (fun A => f (pair A, pivot A))

theorem measurable_test {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    Measurable (test f) :=
  (hf.comp (measurable_pair.prodMk measurable_pivot)).indicator measurable_box

/-- The joint pushforward on a half-open fundamental square. -/
theorem surface_integral {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, test f A ∂surface (axes 3)) = ∫⁻ p, avg f p := by
  let S : Set (Frame 3) := {A | 0 < D (axes 3) A ∧ D (axes 3) A ≤ 1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_D _).measurable).inter
      (measurableSet_le (continuous_D _).measurable measurable_const)
  rw [surface, Nat.cast_ofNat, lintegral_smul_measure, smul_eq_mul,
    lintegral_map (measurable_test hf) (measurable_normal _), ← lintegral_indicator hS]
  refine Eq.trans ?_ (cone_integral hf)
  refine congrArg ((3 : ℝ≥0∞) * ·) (lintegral_congr fun A => ?_)
  have h : A ∈ cone univ ↔ A ∈ S ∧ normal (axes 3) A ∈ box := by
    simp only [cone, sector, slice, S, mem_ofPred_eq, mem_inter_iff, mem_univ, and_true]
    tauto
  by_cases h₁ : A ∈ S <;> by_cases h₂ : normal (axes 3) A ∈ box <;>
    simp [onCone, test, h, h₁, h₂]

/-- Mark restrictions include all Borel subsets of the half-open square. -/
theorem surface_rect {s : Set Pair} {T : Set Mark} (hs : MeasurableSet s)
    (hT : MeasurableSet T) (hsub : T ⊆ square) :
    surface (axes 3) (slice s ∩ pivot ⁻¹' T) = volume s * volume T := by
  let F := (s ×ˢ T).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator (hs.prod hT)
  have he : (slice s ∩ pivot ⁻¹' T).indicator (1 : Frame 3 → ℝ≥0∞) = test F := by
    funext A
    classical
    simp only [test, F, pair, slice, indicator, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      mem_prod, Pi.one_apply]
    split_ifs <;> first | rfl | tauto
  have ha (p : Pair) : avg F p = s.indicator (fun _ => volume T) p := by
    by_cases hp : p ∈ s
    · have hi (m : Mark) : F (p,m) = T.indicator (1 : Mark → ℝ≥0∞) m := by
        by_cases hm : m ∈ T
        · exact (indicator_of_mem (show (p,m) ∈ s ×ˢ T from ⟨hp,hm⟩) _).trans
            (indicator_of_mem hm (1 : Mark → ℝ≥0∞)).symm
        exact (indicator_of_notMem (show (p,m) ∉ s ×ˢ T from fun h => hm h.2) _).trans
          (indicator_of_notMem hm (1 : Mark → ℝ≥0∞)).symm
      simp only [avg,hi,indicator_of_mem hp]
      rw [lintegral_indicator_one hT, Measure.restrict_apply hT, inter_eq_self_of_subset_left hsub]
    simp [avg,F,indicator,hp]
  rw [← lintegral_indicator_one ((measurable_slice hs).inter (hT.preimage measurable_pivot)),
    he,surface_integral hf]
  simp_rw [ha]
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

end
end GrossCrossings.Directional.HaarMarked
