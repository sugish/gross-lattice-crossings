import GrossCrossings.Directional.ThreePrimitiveLaw

/-! # The length pushforward for a fixed bound on the unsigned mark

The map to the two lengths forgets signs. We integrate over ordered
primitive pairs before dividing by four. The strict product cutoff in
the frame count and the closed cutoff on the ambient side agree almost
everywhere. No measurable selection of shortest vectors is required.
-/

namespace GrossCrossings.Directional.ThreeMarkedMeasure

noncomputable section

open MeasureTheory Filter ThreeIncidence ThreeFrameRealization ThreeMarkPerturb
open scoped RealInnerProductSpace ENNReal

abbrev E := ThreeIncidence.Space

def lengths (p : E × E) : ℝ × ℝ := (‖p.1‖, ‖p.2‖)

def sector (c : ℝ) : Set (E × E) :=
  {p | ‖p.1‖ ≤ ‖p.2‖ ∧ 2 * |⟪p.1, p.2⟫| ≤ c * ‖p.1‖ ^ 2}

theorem lengths_measurable : Measurable lengths :=
  measurable_fst.norm.prodMk measurable_snd.norm

theorem sector_closed (c : ℝ) : IsClosed (sector c) := by
  have h : Continuous (fun p : E × E => 2 * |⟪p.1, p.2⟫|) := by fun_prop
  have h' : Continuous (fun p : E × E => c * ‖p.1‖ ^ 2) := by fun_prop
  exact (isClosed_le continuous_fst.norm continuous_snd.norm).inter (isClosed_le h h')

/-- The unnormalized length measure before applying a product cutoff. -/
def lengthMeasure (c : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (sector c)).map lengths

variable {S : Set (ℝ × ℝ)} {c : ℝ}

theorem lengthMeasure_apply (c : ℝ) (hS : MeasurableSet S) :
    lengthMeasure c S = volume (sector c ∩ lengths ⁻¹' S) := by
  rw [lengthMeasure, Measure.map_apply lengths_measurable hS,
    Measure.restrict_apply (lengths_measurable hS), Set.inter_comm]

theorem lengthMeasure_Iic (a b c : ℝ) :
    lengthMeasure c (Set.Iic (a,b)) =
      volume {p : E × E | ‖p.1‖ ≤ ‖p.2‖ ∧ 2 * |⟪p.1, p.2⟫| ≤ c * ‖p.1‖ ^ 2 ∧
        ‖p.1‖ ≤ a ∧ ‖p.2‖ ≤ b} := by
  rw [lengthMeasure_apply c measurableSet_Iic]
  congr 1
  ext p
  exact and_assoc

theorem lengthMeasure_ae (c : ℝ) :
    ∀ᵐ p ∂lengthMeasure c, 0 ≤ p.1 ∧ p.1 ≤ p.2 := by
  have h : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  refine (ae_map_iff lengths_measurable.aemeasurable h).mpr ?_
  filter_upwards [ae_restrict_mem (sector_closed c).measurableSet] with p hp
  exact ⟨norm_nonneg _, hp.1⟩

theorem boundary_null (c : ℝ) :
    lengthMeasure c {p | p.1 * p.2 ^ 2 = 1} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ^ 2 = 1} :=
    measurableSet_eq_fun (measurable_fst.mul (measurable_snd.pow_const (2 : ℕ))) measurable_const
  rw [lengthMeasure_apply c hs]
  exact measure_mono_null (fun _ hp => Or.inr hp.2) (ThreeNull.vertical_null 0)

def clipped (S : Set (ℝ × ℝ)) := S ∩ {p | p.1 * p.2 ^ 2 < 1}

theorem clipped_measurable (hS : MeasurableSet S) : MeasurableSet (clipped S) :=
  hS.inter (measurableSet_lt (measurable_fst.mul (measurable_snd.pow_const (2 : ℕ)))
    measurable_const)

theorem clipped_closed (c : ℝ) (S : Set (ℝ × ℝ)) :
    lengthMeasure c (clipped S) = lengthMeasure c (S ∩ {p | p.1 * p.2 ^ 2 ≤ 1}) := by
  apply measure_congr
  have he : ∀ᵐ p ∂lengthMeasure c, p.1 * p.2 ^ 2 ≠ 1 := by
    simpa only [ae_iff, ne_eq, not_not] using boundary_null c
  filter_upwards [he] with p hp
  change (p ∈ S ∧ p.1 * p.2 ^ 2 < 1) = (p ∈ S ∧ p.1 * p.2 ^ 2 ≤ 1)
  exact propext (and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h hp⟩)

/-- A Borel set of lengths and an upper cutoff on the mark. -/
def test (c : ℝ) (S : Set (ℝ × ℝ)) (s t z : ℝ) : Prop := (s,t) ∈ S ∧ z ≤ c

def productRegion (x y : ℝ) := {p : ℝ × ℝ | p.1 / p.2 ≤ x ∧ p.1 * p.2 ^ 2 ≤ y}

def lengthRegion (T x : ℝ) := {p : ℝ × ℝ | p.1 / p.2 ≤ x ∧ p.2 ≤ T}

theorem productRegion_measurable (x y : ℝ) : MeasurableSet (productRegion x y) :=
  (measurableSet_le (measurable_fst.div measurable_snd) measurable_const).inter
    (measurableSet_le (measurable_fst.mul (measurable_snd.pow_const (2 : ℕ))) measurable_const)

theorem lengthRegion_measurable (T x : ℝ) : MeasurableSet (lengthRegion T x) :=
  (measurableSet_le (measurable_fst.div measurable_snd) measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)

theorem productTest_eq (c x y : ℝ) : productTest c x y = test c (productRegion x y) := by
  funext s t z
  exact propext and_assoc.symm

theorem lengthTest_eq (T x c : ℝ) : lengthTest T x c = test c (lengthRegion T x) := by
  funext s t z
  exact propext and_assoc.symm

/-- The value of the angular cutoff can exceed one in measurability
questions. Only the minimum of the cutoff and one has geometric effect. -/
theorem markedFrames_eq (L : Lattice) (c : ℝ) (S : Set (ℝ × ℝ)) :
    markedFrames L (test c S) =
      primitive L ∩ (sector (min c 1) ∩ lengths ⁻¹' clipped S) := by
  ext p
  constructor
  · rintro ⟨hf, hprod, hlen, hz⟩
    have hp : p ∈ frames L ‖p.1‖ ‖p.2‖ := ⟨hf, le_rfl, le_rfl⟩
    have hs := sq_pos_of_pos (norm_pos_iff.mpr (show p.1 ≠ 0 from hf.indep.ne_zero 0))
    refine ⟨ThreePrimitiveLaw.primitive_of_frame hp, ⟨hf.ordered, ?_⟩, hlen, hprod⟩
    exact (div_le_iff₀ hs).mp (le_min hz ((div_le_one hs).mpr hf.reduced))
  rintro ⟨hp, ⟨ho, hred⟩, hlen, hprod⟩
  have hs := sq_pos_of_pos (norm_pos_iff.mpr (show p.1 ≠ 0 from hp.2.2.1.ne_zero 0))
  have hz : mark p.1 p.2 ≤ min c 1 := (div_le_iff₀ hs).mpr hred
  have hframe : p ∈ frames L ‖p.1‖ ‖p.2‖ := by
    rw [ThreePrimitiveLaw.frames_eq]
    exact ⟨hp, ho, (div_le_one hs).mp (hz.trans (min_le_right _ _)), le_rfl, le_rfl⟩
  exact ⟨hframe.1, hprod, hlen, hz.trans (min_le_left _ _)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : ℝ≥0∞}
    (Λ : Ω → Lattice)

/-- Ordered-pair intensity, allowing an unbounded length region.
The statement precedes any conversion to a real-valued integral. -/
theorem marked_lintegral (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (c : ℝ) (hS : MeasurableSet S) :
    Measurable (fun ω => Measure.count (markedFrames (Λ ω) (test c S))) ∧
    (∫⁻ ω, Measure.count (markedFrames (Λ ω) (test c S)) ∂μ) =
      κ * lengthMeasure (min c 1) (clipped S) := by
  simp only [markedFrames_eq, lengthMeasure_apply _ (clipped_measurable hS)]
  exact hm _ ((sector_closed _).measurableSet.inter (lengths_measurable (clipped_measurable hS)))

/-- The selected ambient frame need not depend measurably on the sample. -/
def Good (Λ : Ω → Lattice) (μ : Measure Ω) (f g : Ω → E) : Prop :=
  ∀ᵐ ω ∂μ, ThreeSaturation.Frame (Λ ω) (f ω) (g ω) ∧
    ‖f ω‖ < ‖g ω‖ ∧ 2 * |⟪f ω, g ω⟫| < ‖f ω‖^2 ∧ ‖f ω‖ * ‖g ω‖^2 ≠ 1

theorem good_of_frame (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    {f g : Ω → E} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) : Good Λ μ f g := by
  filter_upwards [hm.ae_regular 0 0] with ω hω
  have h := hf ω
  obtain ⟨h₁,h₂,_,_,h₃⟩ := hω _ (mem_primitive h)
  exact ⟨h, lt_of_le_of_ne h.ordered h₁, lt_of_le_of_ne h.reduced h₂, h₃⟩

variable [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]

theorem exists_good (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ) :
    ∃ f g : Ω → E, (∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) ∧ Good Λ μ f g := by
  have hex (ω : Ω) : ∃ u v, ThreeSaturation.Frame (Λ ω) u v := by
    obtain ⟨_, hx, _, hy, hi, _⟩ := (ThreeJointLaw.second_le (Λ ω) _).mp le_rfl
    exact ThreeFrameRealization.exists_frame hx hy hi
  choose f g hf using hex
  exact ⟨f, g, hf, good_of_frame Λ hm hf⟩

variable {f g : Ω → E}

/-- This identifies the count under the Borel formula with the actual
event count. In particular it proves almost sure finiteness even for a
region extending arbitrarily far into the cusp. -/
theorem count_ae (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (P : ℝ → ℝ → ℝ → Prop) :
    ∀ᵐ ω ∂μ, (markedFrames (Λ ω) P).Finite ∧
      (markedEvent P (f ω) (g ω) ↔ Measure.count (markedFrames (Λ ω) P) ≠ 0) := by
  filter_upwards [hF] with ω hω
  obtain ⟨hf,hlt,hred,hb⟩ := hω
  obtain ⟨hy,hn⟩ := marked_count (hc ω) hf hlt hred hb P
  by_cases he : markedEvent P (f ω) (g ω)
  · have hpos : 0 < (markedFrames (Λ ω) P).ncard := by rw [hy he]; decide
    have hfin := Set.finite_of_ncard_pos hpos
    refine ⟨hfin, iff_of_true he ?_⟩
    rw [Ne, Measure.count_eq_zero_iff]
    exact (Set.ncard_pos hfin).mp hpos |>.ne_empty
  rw [hn he]
  simp [he]

/-- Event measurability needs no measurability assumption on the choice
of frame. Completeness transfers it from the nonzero count event. -/
theorem event_measurable [μ.IsComplete]
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (c : ℝ) (hS : MeasurableSet S) :
    MeasurableSet {ω | markedEvent (test c S) (f ω) (g ω)} := by
  let T := {ω | Measure.count (markedFrames (Λ ω) (test c S)) ≠ 0}
  have hT : MeasurableSet T :=
    (marked_lintegral Λ hm c hS).1 (measurableSet_singleton 0).compl
  apply NullMeasurableSet.measurable_of_complete (μ := μ)
  apply (hT.nullMeasurableSet : NullMeasurableSet T μ).congr
  filter_upwards [count_ae Λ hc hF (test c S)] with ω hω
  exact propext hω.2.symm

/-- The expected signed frame count, divided by four. Neither a finite
volume nor a separate integrability assumption is needed. -/
theorem marked_mean (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (c : ℝ) (hS : MeasurableSet S) :
    (∫ ω, ((markedFrames (Λ ω) (test c S)).ncard : ℝ) ∂μ) / 4 =
      (κ * lengthMeasure (min c 1) (clipped S)).toReal / 4 := by
  obtain ⟨hmeas,hmean⟩ := marked_lintegral Λ hm c hS
  let F := fun ω => Measure.count (markedFrames (Λ ω) (test c S))
  have hfin := count_ae Λ hc hF (test c S)
  have he : ∀ᵐ ω ∂μ, F ω = ((markedFrames (Λ ω) (test c S)).ncard : ℝ≥0∞) := by
    filter_upwards [hfin] with ω hω
    dsimp only [F]
    rw [Measure.count_apply_finite _ hω.1, Set.ncard_eq_toFinset_card _ hω.1]
  have htop : ∀ᵐ ω ∂μ, F ω < ∞ := by
    filter_upwards [he] with ω hω
    rw [hω]
    exact ENNReal.natCast_lt_top _
  have he' : (fun ω => ((markedFrames (Λ ω) (test c S)).ncard : ℝ)) =ᵐ[μ]
      (fun ω => (F ω).toReal) := by
    filter_upwards [he] with ω hω
    rw [hω, ENNReal.toReal_natCast]
  rw [integral_congr_ae he', integral_toReal (show Measurable F from hmeas).aemeasurable htop]
  exact congrArg (fun x : ℝ≥0∞ => x.toReal / 4) hmean

theorem event_mass [μ.IsComplete] [IsFiniteMeasure μ]
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (c : ℝ) (hS : MeasurableSet S) :
    μ.real {ω | markedEvent (test c S) (f ω) (g ω)} =
      (κ * lengthMeasure (min c 1) (clipped S)).toReal / 4 :=
  (marked_mass Λ f g _ hc hF (event_measurable Λ hm hc hF c hS)).trans
    (marked_mean Λ hm hc hF c hS)

theorem product_measurable [μ.IsComplete]
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (c x y : ℝ) :
    MeasurableSet {ω | markedEvent (productTest c x y) (f ω) (g ω)} := by
  rw [productTest_eq]
  exact event_measurable Λ hm hc hF c (productRegion_measurable _ _)

theorem length_measurable [μ.IsComplete]
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (t x c : ℝ) :
    MeasurableSet {ω | markedEvent (lengthTest t x c) (f ω) (g ω)} := by
  rw [lengthTest_eq]
  exact event_measurable Λ hm hc hF c (lengthRegion_measurable _ _)

theorem product_mean (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (hc1 : c ≤ 1) (x y : ℝ) :
    (∫ ω, ((markedFrames (Λ ω) (productTest c x y)).ncard : ℝ) ∂μ) / 4 =
      (κ * lengthMeasure c (clipped (productRegion x y))).toReal / 4 := by
  rw [productTest_eq, marked_mean Λ hm hc hF c (productRegion_measurable _ _), min_eq_left hc1]

theorem length_mean (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (hc1 : c ≤ 1) (t x : ℝ) :
    (∫ ω, ((markedFrames (Λ ω) (lengthTest t x c)).ncard : ℝ) ∂μ) / 4 =
      (κ * lengthMeasure c (clipped (lengthRegion t x))).toReal / 4 := by
  rw [lengthTest_eq, marked_mean Λ hm hc hF c (lengthRegion_measurable _ _), min_eq_left hc1]

/-- At the cut y = 1 the omitted hyperbola is a null set. -/
theorem product_unclip (c x : ℝ) {y : ℝ} (hy : y ≤ 1) :
    lengthMeasure c (clipped (productRegion x y)) = lengthMeasure c (productRegion x y) := by
  rw [clipped_closed, Set.inter_eq_self_of_subset_left]
  exact fun _ hp => hp.2.trans hy

/-- Under the length pushforward, s ≤ t ≤ 1 implies s t² ≤ 1. -/
theorem length_unclip (c x : ℝ) {T : ℝ} (hT : T ≤ 1) :
    lengthMeasure c (clipped (lengthRegion T x)) = lengthMeasure c (lengthRegion T x) := by
  rw [clipped_closed]
  apply measure_congr
  filter_upwards [lengthMeasure_ae c] with p hp
  apply propext
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have ht : p.2 ≤ 1 := h.2.trans hT
  exact mul_le_one₀ (hp.2.trans ht) (sq_nonneg _) (pow_le_one₀ (hp.1.trans hp.2) ht)

theorem product_mean_closed (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (hc1 : c ≤ 1) (x : ℝ) {y : ℝ} (hy : y ≤ 1) :
    (∫ ω, ((markedFrames (Λ ω) (productTest c x y)).ncard : ℝ) ∂μ) / 4 =
      (κ * lengthMeasure c (productRegion x y)).toReal / 4 := by
  rw [product_mean Λ hm hc hF hc1, product_unclip _ _ hy]

theorem length_mean_closed (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : Good Λ μ f g) (hc1 : c ≤ 1) {t : ℝ} (ht : t ≤ 1) (x : ℝ) :
    (∫ ω, ((markedFrames (Λ ω) (lengthTest t x c)).ncard : ℝ) ∂μ) / 4 =
      (κ * lengthMeasure c (lengthRegion t x)).toReal / 4 := by
  rw [length_mean Λ hm hc hF hc1, length_unclip _ _ ht]

end

end GrossCrossings.Directional.ThreeMarkedMeasure
