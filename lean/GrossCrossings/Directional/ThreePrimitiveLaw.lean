import GrossCrossings.Directional.ThreeJointLaw
import GrossCrossings.Directional.ThreeFrameRealization

/-! # Joint lower tail from the primitive frame formula

The null-set argument only needs the ordered primitive pairs. In
particular it does not assert that arbitrary nonsaturated pairs avoid
equal lengths. Both conventions for the successive lengths agree.
-/

namespace GrossCrossings.Directional.ThreePrimitiveLaw

noncomputable section

open MeasureTheory Filter Topology ThreeIncidence ThreeMinimaTransfer
open ThreeFrameRealization
open scoped RealInnerProductSpace ENNReal

variable {a b Z : ℝ} {c : ℝ≥0∞}

theorem minima_eq (L : Lattice) :
    ThreeJointLaw.minima L = ThreeFrameRealization.minima L := by
  unfold ThreeJointLaw.minima ThreeFrameRealization.minima
  congr 1
  · congr 1
    ext x
    simp only [Set.mem_image, ThreeJointLaw.singles, Set.mem_ofPred_eq, and_assoc]
  · congr 1
    ext x
    simp only [Set.mem_image, ThreeJointLaw.pairs, Set.mem_ofPred_eq, Prod.exists,
      and_assoc, exists_and_left]

theorem primitive_of_frame {L : Lattice} {p : Space × Space} (hp : p ∈ frames L a b) :
    p ∈ primitive L := by
  refine ⟨hp.1.left.1, hp.1.right.1, hp.1.indep, ?_⟩
  simpa only [ThreeSaturation.plane, sliceL, spanPair, ThreePlaneUnique.plane,
    Matrix.range_cons_cons_empty, inf_assoc, inf_idem] using hp.1.saturated

/-- The closed reduction sector in the space of all ordered pairs. -/
def sector (a b : ℝ) : Set (Space × Space) :=
  {p | ‖p.1‖ ≤ ‖p.2‖ ∧ 2 * |⟪p.1, p.2⟫| ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ≤ a ∧ ‖p.2‖ ≤ b}

theorem sector_closed (a b : ℝ) : IsClosed (sector a b) := by
  have h₁ : Continuous (fun p : Space × Space => ‖p.1‖) := continuous_fst.norm
  have h₂ : Continuous (fun p : Space × Space => ‖p.2‖) := continuous_snd.norm
  have h₃ : Continuous (fun p : Space × Space => 2 * |⟪p.1, p.2⟫|) := by fun_prop
  have h₄ : Continuous (fun p : Space × Space => ‖p.1‖ ^ 2) := h₁.pow 2
  exact (isClosed_le h₁ h₂).inter ((isClosed_le h₃ h₄).inter
    ((isClosed_le h₁ continuous_const).inter (isClosed_le h₂ continuous_const)))

theorem frames_eq (L : Lattice) (a b : ℝ) :
    frames L a b = primitive L ∩ sector a b := by
  ext ⟨u,v⟩
  constructor
  · intro hp
    exact ⟨primitive_of_frame hp, hp.1.ordered, hp.1.reduced, hp.2⟩
  rintro ⟨⟨hu,hv,hi,he⟩, hsector⟩
  refine (frame_iff L a b u v).mpr ⟨hu,hv,hi,?_,hsector⟩
  intro w hw hw'
  rw [ThreePlaneUnique.plane, Matrix.range_cons_cons_empty] at hw'
  have hs : w ∈ ThreeSaturation.plane L u v := ⟨hw, hw'⟩
  rw [he, Submodule.mem_span_pair] at hs
  obtain ⟨m,n,hmn⟩ := hs
  exact ⟨m,n,hmn.symm⟩

/-- The remaining real-variable input and normalization. The first
identity is the scalar specialization of the ordered-pair intensity
with the usual value of zeta at two. -/
structure SectorVolume (c : ℝ≥0∞) (Z : ℝ) : Prop where
  intensity : c.toReal * (8 * Real.pi ^ 2) = 48 / Z
  polar : ∀ a b : ℝ, 0 < a → a ≤ b →
    (volume (sector a b)).toReal =
      8 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..a, x^3 * ∫ y in x..b, y

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)

/-- The regularity and no-cut hypotheses in the incidence argument
follow simultaneously from the primitive formula. -/
theorem ae_regular {μ : Measure Ω}
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c) (a b : ℝ) :
    ∀ᵐ ω ∂μ, Regular (Λ ω) a b ∧ ∀ p ∈ frames (Λ ω) a b, ‖p.1‖ ≠ a := by
  filter_upwards [hm.ae_regular a b] with ω hω
  constructor
  · intro p hp
    obtain ⟨hne, hne', _⟩ := hω p (primitive_of_frame hp)
    exact ⟨lt_of_le_of_ne hp.1.ordered hne, lt_of_le_of_ne hp.1.reduced hne'⟩
  exact fun p hp => (hω p (primitive_of_frame hp)).2.2.1

/-- Only the primitive Borel mean and an ordinary sector volume are
needed to compute the mean number of reduced frames. -/
theorem reduced_mean [∀ ω, DiscreteTopology (Λ ω)] {μ : Measure Ω}
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c) (hs : SectorVolume c Z) :
    ThreeJointLaw.FrameMean Λ μ Z := by
  intro x y hx hxy
  obtain ⟨hmeas, hmean⟩ := hm (sector x y) (sector_closed x y).measurableSet
  let f := fun ω => Measure.count (primitive (Λ ω) ∩ sector x y)
  have hf (ω : Ω) : f ω = ((frames (Λ ω) x y).ncard : ℝ≥0∞) := by
    dsimp only [f]
    rw [← frames_eq, Measure.count_apply_finite _ (finite_frames _ _ _),
      Set.ncard_eq_toFinset_card _ (finite_frames _ _ _)]
  have hfin : ∀ᵐ ω ∂μ, f ω < ∞ := Eventually.of_forall fun ω => by
    rw [hf]
    exact ENNReal.natCast_lt_top _
  have he : ThreeJointLaw.count Λ x y = fun ω => (f ω).toReal := by
    funext ω
    rw [hf, ENNReal.toReal_natCast]
    rfl
  change (∫⁻ ω, f ω ∂μ) = _ at hmean
  rw [he, integral_toReal (show Measurable f from hmeas).aemeasurable hfin,
    hmean, ENNReal.toReal_mul, hs.polar x y hx hxy, ← mul_assoc, hs.intensity,
    ThreeFrameIntegral.joint]
  ring

variable [TopologicalSpace Ω] [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (μ : ProbabilityMeasure Ω) [(μ : Measure Ω).IsOpenPosMeasure]
    {ι : Type*} {l : Filter ι}

/-- No separate generic-length hypothesis is required. -/
theorem joint_law (hZ : 0 < Z)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hN : ThreeJointLaw.PlaneMeasurable Λ)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) c)
    (hs : SectorVolume c Z)
    (π : ThreeOpenFrames.Bases → Ω)
    (ho : IsOpenMap π) (hp : ∀ p : ThreeOpenFrames.Bases, ∀ i, p.val i ∈ Λ (π p))
    {ν : ι → ProbabilityMeasure (ℝ × ℝ)}
    (hweak : Tendsto ν l (𝓝 (ThreeJointLaw.law Λ μ hN))) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => cdf (ν i) a b) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b})) ∧
    (μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} ≤ ThreeJointLaw.J a b Z ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} = ThreeJointLaw.J a b Z ↔ a*b^2 ≤ 1) ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} < ThreeJointLaw.J a b Z ↔ 1 < a*b^2) := by
  have hmean := reduced_mean Λ hm hs
  have hlim := tendsto_cdf_of_null_frontier hweak
    (ThreeJointLaw.null_frontier Λ μ hN hZ hmean ha hab)
  rw [ThreeJointLaw.cdf_law] at hlim
  refine ⟨hlim, ?_⟩
  rw [ThreeJointLaw.J_eq]
  have hreg := ae_regular Λ hm a b
  exact ThreeIncidence.joint_law Λ hab hc (hreg.mono fun _ h => h.1)
    (hreg.mono fun _ h => h.2) (hN _ _ hab)
    (ThreeJointLaw.count_integrable Λ hZ hmean ha hab) (hmean a b ha hab)
    (ThreeOpenFrames.positive_of_openMap Λ hab π ho hp)

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (Γ : ∀ i, X i → Lattice)
    [∀ i x, DiscreteTopology (Γ i x)] [∀ i x, IsZLattice ℝ (Γ i x)]
    (ν : ∀ i, ProbabilityMeasure (X i)) (hΓ : ∀ i, ThreeJointLaw.PlaneMeasurable (Γ i))

/-- An ensemble of actual lattices. The finite samples may have ties and
need no mean value hypothesis. Their plane counts are measurable by
`ThreeJointLaw.planeMeasurable_of_countable` for discrete countable samples. -/
theorem samples (hZ : 0 < Z)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hN : ThreeJointLaw.PlaneMeasurable Λ)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) c)
    (hs : SectorVolume c Z)
    (π : ThreeOpenFrames.Bases → Ω)
    (ho : IsOpenMap π) (hp : ∀ p : ThreeOpenFrames.Bases, ∀ i, p.val i ∈ Λ (π p))
    (hweak : Tendsto (fun i => ThreeJointLaw.law (Γ i) (ν i) (hΓ i)) l
      (𝓝 (ThreeJointLaw.law Λ μ hN))) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b}) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b})) ∧
    (μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} ≤ ThreeJointLaw.J a b Z ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} = ThreeJointLaw.J a b Z ↔ a*b^2 ≤ 1) ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} < ThreeJointLaw.J a b Z ↔ 1 < a*b^2) := by
  simpa only [ThreeJointLaw.cdf_law] using
    joint_law Λ μ hZ hc hN hm hs π ho hp hweak ha hab

end

end GrossCrossings.Directional.ThreePrimitiveLaw
