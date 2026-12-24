import GrossCrossings.Directional.WindowTransferOrbit
import GrossCrossings.Directional.WindowTies
import GrossCrossings.Directional.WindowTripleLabels

/-!
# Fixed thresholds from the primitive frame mean on lattices

The mean formula is used before projecting to shapes, where the
equidistribution input lives. The basis representing each lattice may
be chosen discontinuously. No measurability of the chosen labels is
required, even for samples with positive tie probability.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowFixed

open MeasureTheory Filter Topology
open scoped ENNReal

variable {R X Ω ι : Type*} [TopologicalSpace R] [TopologicalSpace X]
    {π : R → X} {e : R → (Space ≃L[ℝ] Space)}
    {L : Submodule ℤ Space} {Λ : R → Submodule ℤ Space}
    {F : X → Observation}

/-- The same measured lengths and sign orbit are obtained from
some ordered minimizing triple in each basis representative. -/
structure Chart (π : R → X) (e : R → (Space ≃L[ℝ] Space))
    (L : Submodule ℤ Space) (Λ : R → Submodule ℤ Space) (F : X → Observation) : Prop where
  quotient : IsOpenQuotientMap π
  moving : Continuous (fun r => (e r).toContinuousLinearMap)
  basis : ∀ r x, x ∈ Λ r ↔ (e r).symm x ∈ L
  realizes : ∀ r, ∃ t : Triple,
    WindowVoronoi.Shortest (Λ r) (t 0) (t 1) (t 2) ∧ F (π r) = observe t

theorem Chart.continuous_at (H : Chart π e L Λ F) {r : R}
    [DiscreteTopology (Λ r)]
    (hu : ∀ x ∈ Λ r, ∀ y ∈ Λ r, ‖x‖ = ‖y‖ → x = y ∨ x = -y) :
    ContinuousAt F (π r) := by
  choose v hv hF using H.realizes
  apply continuous_at_shape H.quotient H.moving hF
  refine ⟨r,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · exact (hv r).pair.indep.ne_zero 0
    · exact (hv r).pair.indep.ne_zero 1
    exact (hv r).independent.ne_zero 0
  exact WindowVoronoi.labels (v := v) H.moving.continuousAt
    (Eventually.of_forall H.basis) (Eventually.of_forall hv) hu

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    {m : Measure Ω} {μ : ProbabilityMeasure X}
    {r : Ω → R} {c : ℝ≥0∞} [∀ s, DiscreteTopology (Λ s)]

/-- The frame mean is on the original lattice space. For the descent
we need measurability only of the projection and the continuity set. -/
theorem Chart.ae_continuous (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (ThreeFrameRealization.primitive ∘ (Λ ∘ r)) c) :
    ∀ᵐ x ∂(μ : Measure X), ContinuousAt F x := by
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable
    (IsGδ.setOfPred_continuousAt F).measurableSet).mpr
  let : ∀ ω, DiscreteTopology ((Λ ∘ r) ω) := fun ω =>
    (inferInstance : DiscreteTopology (Λ (r ω)))
  exact (WindowTies.ae_unique (Λ ∘ r) hm).mono fun _ h => H.continuous_at h

variable [HasOuterApproxClosed X] {ν : ι → ProbabilityMeasure X} {l : Filter ι}

/-- Weak convergence of the three successive lengths and angular
sign orbit under equidistribution of the shape samples. -/
theorem Chart.joint_law [MeasurableSingletonClass X] [l.IsCountablyGenerated]
    (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (ThreeFrameRealization.primitive ∘ (Λ ∘ r)) c)
    (hs : ∀ i, ∃ S : Set X, S.Countable ∧ ∀ᵐ x ∂(ν i : Measure X), x ∈ S)
    (h : Tendsto ν l (𝓝 μ)) :
    ∃ hμ : AEMeasurable F (μ : Measure X), ∃ hn : ∀ i, AEMeasurable F (ν i : Measure X),
      Tendsto (fun i => (ν i).map (hn i)) l (𝓝 (μ.map hμ)) := by
  have hc := H.ae_continuous hp hm
  have hn (i : ι) : AEMeasurable F (ν i : Measure X) := by
    obtain ⟨S,hS,ha⟩ := hs i
    exact ThreeFiniteSupport.of_countable hS ha F
  exact ⟨ae_observe hc, hn, weak_map h (ae_observe hc) hn hc⟩

/-- Fixed conditioning windows and joint events. Boundary nullity
is required for the limit only, and only inside the window for Q. -/
theorem Chart.conditional_law {D Q : Set Observation}
    (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (ThreeFrameRealization.primitive ∘ (Λ ∘ r)) c)
    (h : Tendsto ν l (𝓝 μ))
    (hd : ∀ᵐ x ∂(μ : Measure X), F x ∉ frontier D)
    (hq : ∀ᵐ x ∂(μ : Measure X), F x ∈ D → F x ∉ frontier Q)
    (hpos : 0 < (μ : Measure X).real (F ⁻¹' D)) :
    (∀ᶠ i in l, 0 < (ν i : Measure X).real (F ⁻¹' D)) ∧
    Tendsto (fun i => ThreeConditionalPortmanteau.conditional (ν i) (F ⁻¹' D) (F ⁻¹' Q)) l
      (𝓝 (ThreeConditionalPortmanteau.conditional μ (F ⁻¹' D) (F ⁻¹' Q))) := by
  have ha := H.ae_continuous hp hm
  have hnull : ∀ᵐ x ∂(μ : Measure X), x ∉ frontier (F ⁻¹' D) := by
    filter_upwards [ha, hd] with x hx hx' hmem
    exact hx' (ThreeConditionalPortmanteau.frontier_at hx hmem)
  have hz : (μ : Measure X) (frontier (F ⁻¹' D)) = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  refine ThreeConditionalPortmanteau.statistic h hz hpos ?_ ?_
  · exact ha.mono fun _ hx _ => hx
  · exact hq.mono fun x hx hy => hx (show x ∈ F ⁻¹' D from interior_subset hy)

end GrossCrossings.Directional.WindowFixed
