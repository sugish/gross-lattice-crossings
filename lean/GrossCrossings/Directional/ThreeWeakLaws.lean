import GrossCrossings.Directional.ThreeShapeLaws
import GrossCrossings.Directional.ThreeUniformCube
import GrossCrossings.Directional.ThreePiLimit
import GrossCrossings.Directional.ThreeOrthantUnion
import GrossCrossings.Directional.ThreeCubeOrthant
import GrossCrossings.Directional.ThreeVectorCdf
import GrossCrossings.Directional.ThreeFiniteSupport

/-! # Weak convergence of both conditional distributions

The law on the right is the product of three copies of Lebesgue
measure restricted to [0,1]. We work on the ambient real coordinate
space, so support of the approximants on the cube need not be assumed.
-/

namespace GrossCrossings.Directional.ThreeWeakLaws

noncomputable section

open MeasureTheory Set Filter Topology ThreeIncidence ThreeFrameRealization
open ThreeZetaIntensity ThreeMarkedTransfer ThreeMarkContinuity ThreeTwoLaws

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : ι → ProbabilityMeasure Ω}
    {l : Filter ι} [l.IsCountablyGenerated]

/-- Pointwise lower-box convergence implies weak convergence. -/
theorem cube_limit {ρ : ι → ProbabilityMeasure (Fin 3 → ℝ)}
    (h : ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
      Tendsto (fun i => (ρ i : Measure _).real (Icc 0 b)) l (𝓝 (∏ j, b j))) :
    Tendsto ρ l (𝓝 ThreeUniformCube.law) := by
  have hs : (ThreeUniformCube.law : Measure (Fin 3 → ℝ)).real (Icc 0 1) = 1 := by
    simpa using ThreeUniformCube.cube 1 (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ThreePiLimit.weak (ThreeOrthantUnion.boxes (ThreeCubeOrthant.orthant hs ?_))
  intro b hb
  rw [ThreeUniformCube.cube b hb]
  exact h b hb

/-- The total definition of the conditional law uses a default measure
on empty events. Under these hypotheses it is eventually the actual
pushforward and its limit is the product measure. -/
theorem weak {D : Set Ω} {p : ℝ} {F : Fin 3 → Ω → ℝ}
    (h : BoxLimit ν l D p F) (hD : MeasurableSet D)
    (hf : ∀ᶠ i in l, AEMeasurable (ThreeConditionalVector.vector F) (ν i : Measure Ω)) :
    Tendsto (fun i => ThreeConditionalVector.law (ν i) D F) l
      (𝓝 ThreeUniformCube.law) :=
  cube_limit (ThreeVectorCdf.cdf h hD hf)

/-- The unconditioned mass and eventual positivity are retained alongside
the weak limit. -/
def Result (ρ : ι → ProbabilityMeasure Ω) (L : Filter ι)
    (D : Set Ω) (p : ℝ) (F : Fin 3 → Ω → ℝ) : Prop :=
  BoxLimit ρ L D p F ∧
  Tendsto (fun i => ThreeConditionalVector.law (ρ i) D F) L (𝓝 ThreeUniformCube.law)

theorem of_countable [MeasurableSingletonClass Ω]
    {D : Set Ω} {p : ℝ} {F : Fin 3 → Ω → ℝ}
    (hsupp : ∀ᶠ i in l, ∃ S : Set Ω, S.Countable ∧ ∀ᵐ ω ∂(ν i : Measure Ω), ω ∈ S)
    (h : BoxLimit ν l D p F) (hD : MeasurableSet D) : Result ν l D p F := by
  refine ⟨h, weak h hD ?_⟩
  filter_upwards [hsupp] with i hi
  obtain ⟨_, hS, ha⟩ := hi
  exact ThreeFiniteSupport.aemeasurable hS ha _

variable {X R : Type*} [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {μ : ProbabilityMeasure Ω} {q : Ω → X}

/-- The two conditional weak limits in Theorem 1.2 for samples with
countable support and arbitrary weights. Only shapes are required to
equidistribute. Fixed thresholds include the endpoint B = 1. -/
theorem limits [TopologicalSpace R] [MeasurableSingletonClass Ω]
    (hsupp : ∀ᶠ i in l, ∃ S : Set Ω, S.Countable ∧ ∀ᵐ ω ∂(ν i : Measure Ω), ω ∈ S)
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (π : R → Ω) (hπ : IsOpenQuotientMap π)
    (L : Lattice) (e : R → (Space ≃L[ℝ] Space))
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hΛ : ∀ r v, v ∈ Λ (π r) ↔ (e r).symm v ∈ L)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) primitiveIntensity)
    (hq : IsOpenQuotientMap q) (hmq : Measurable q)
    (hi : ∀ a b, q a = q b → ∃ T : Space ≃ₗᵢ[ℝ] Space, ∀ v, v ∈ Λ a ↔ T v ∈ Λ b)
    (h : Tendsto (fun i => (ν i).map hmq.aemeasurable) l (𝓝 (μ.map hmq.aemeasurable)))
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    let s := fun ω => ‖f ω‖
    let t := fun ω => ‖g ω‖
    let V := fun ω => angle (Λ ω) (f ω) (g ω)
    Result ν l {ω | s ω * t ω ^ 2 ≤ 1} (1 / zetaThree) (productCoords s t V) ∧
    ∀ B ∈ Ioc (0 : ℝ) 1, Result ν l {ω | t ω ≤ B}
      (B^6 / (2 * zetaThree)) (secondCoords s t V B) := by
  obtain ⟨h₁, h₂⟩ := ThreeShapeLaws.limits Λ π hπ L e he hΛ hc hm hq hmq hi h hf
  exact ⟨of_countable hsupp h₁ (ThreeCompletedLaw.product_measurable Λ hm hf),
    fun B hB => of_countable hsupp (h₂ B hB) (ThreeCompletedLaw.second_measurable Λ hm hf B)⟩

end

end GrossCrossings.Directional.ThreeWeakLaws
