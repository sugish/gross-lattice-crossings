import GrossCrossings.Directional.WindowTransferAngles

/-!
# All fixed joint thresholds on the three lengths and absolute cosines

The input frame mean is on lattices before projection to shapes.
Only the limiting measure needs to avoid the faces. Ties and endpoints
may have positive probability in a finite sample.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowFixed

open MeasureTheory Filter Topology ThreeFrameRealization
open scoped ENNReal

/-- Ordered lengths followed by absolute cosines of pairs 01, 02 and 12.
The signed product used for the full orbit is not a seventh cutoff. -/
def six (z : Observation) : Fin 6 → ℝ :=
  ![z.1 0, z.1 1, z.1 2, z.2.1.1, z.2.1.2.1, z.2.1.2.2]

variable {R X Ω ι : Type*} [TopologicalSpace R] [TopologicalSpace X]
    {π : R → X} {e : R → (Space ≃L[ℝ] Space)}
    {L : Submodule ℤ Space} {Λ : R → Submodule ℤ Space}
    {F : X → Observation} [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    {m : Measure Ω} {μ : ProbabilityMeasure X}
    {r : Ω → R} {c : ℝ≥0∞} [∀ s, DiscreteTopology (Λ s)]
    [HasOuterApproxClosed X] {ν : ι → ProbabilityMeasure X} {l : Filter ι}

/-- The full joint CDF converges at every fixed six-tuple. The same
holds on every closed box, including collapsed intervals. Neither the
thresholds nor the tie frequencies need satisfy any extra hypotheses. -/
theorem Chart.six_thresholds (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (primitive ∘ (Λ ∘ r)) c)
    (h : Tendsto ν l (𝓝 μ)) (b : Fin 6 → ℝ) :
    let limit := fun D : Set X => (μ : Measure X) (frontier D) = 0 ∧
      Tendsto (fun i => (ν i : Measure X).real D) l (𝓝 ((μ : Measure X).real D))
    limit {x | ∀ j, six (F x) j ≤ b j} ∧
      ∀ a : Fin 6 → ℝ, limit {x | ∀ j, six (F x) j ∈ Set.Icc (a j) (b j)} := by
  have hface (j : Fin 6) (t : ℝ) : ∀ᵐ x ∂(μ : Measure X), six (F x) j ≠ t := by
    fin_cases j
    · exact H.radii hp hm t 0
    · exact H.radii hp hm t 1
    · exact H.radii hp hm t 2
    · exact (H.cosines hp hm t).mono fun _ h₁ => h₁.1
    · exact (H.cosines hp hm t).mono fun _ h₁ => h₁.2.1
    exact (H.cosines hp hm t).mono fun _ h₁ => h₁.2.2
  have hc (x : X) (hx : ContinuousAt F x) (j : Fin 6) :
      ContinuousAt (fun y => six (F y) j) x := by
    fin_cases j
    · exact continuousAt_pi.mp hx.fst 0
    · exact continuousAt_pi.mp hx.fst 1
    · exact continuousAt_pi.mp hx.fst 2
    · exact hx.snd.fst.fst
    · exact hx.snd.fst.snd.fst
    exact hx.snd.fst.snd.snd
  have hn (x : X) (j : Fin 6) : 0 ≤ six (F x) j := by
    obtain ⟨s,rfl⟩ := H.quotient.surjective x
    obtain ⟨t,_,ht⟩ := H.realizes s
    rw [ht]
    fin_cases j
    · exact norm_nonneg (t 0)
    · exact norm_nonneg (t 1)
    · exact norm_nonneg (t 2)
    · exact abs_nonneg (cosine (t 0) (t 1))
    · exact abs_nonneg (cosine (t 0) (t 2))
    exact abs_nonneg (cosine (t 1) (t 2))
  have he : {x | ∀ j, six (F x) j ≤ b j} =
      {x | ∀ j, six (F x) j ∈ Set.Icc ((0 : Fin 6 → ℝ) j) (b j)} := by
    ext x
    exact ⟨fun h₁ j => ⟨hn x j,h₁ j⟩, fun h₁ j => (h₁ j).2⟩
  rw [he]
  refine (fun hbox => And.intro (hbox 0) hbox) ?_
  intro a
  let D := ThreeConditionalPortmanteau.box (fun j x => six (F x) j) a b
  have hz : ∀ᵐ x ∂(μ : Measure X), x ∉ frontier D := by
    filter_upwards [H.ae_continuous hp hm, ae_all_iff.mpr (fun j => hface j (a j)),
      ae_all_iff.mpr (fun j => hface j (b j))] with x hx ha hb
    exact ThreeConditionalPortmanteau.off_faces (f := fun j x => six (F x) j)
      (hc x hx) (fun j => ⟨ha j,hb j⟩)
  have hz' : (μ : Measure X) (frontier D) = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
  exact ⟨hz', ThreeConditionalPortmanteau.event h hz'⟩

end GrossCrossings.Directional.WindowFixed
