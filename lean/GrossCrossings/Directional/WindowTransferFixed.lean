import GrossCrossings.Directional.ThreeConditionalPortmanteau
import GrossCrossings.Directional.ThreeFiniteSupport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Three lengths and the three angles at fixed thresholds

The order is by successive length. The three absolute cosines with
the product of signed cosines record the sign orbit. A limiting null
set of ambiguous labels may be charged by the finite samples.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowFixed

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Triple := Fin 3 → Space
abbrev Observation := (Fin 3 → ℝ) × (ℝ × ℝ × ℝ) × ℝ

def cosine (v w : Space) : ℝ := ⟪v, w⟫ / (‖v‖ * ‖w‖)

def observe (v : Triple) : Observation :=
  let a := cosine (v 0) (v 1)
  let b := cosine (v 0) (v 2)
  let c := cosine (v 1) (v 2)
  (fun i => ‖v i‖, (|a|, |b|, |c|), a * b * c)

theorem signs {v w : Triple} (h : ∀ i, v i = w i ∨ v i = -w i) :
    observe v = observe w := by
  have hn : (fun i => ‖v i‖) = (fun i => ‖w i‖) := by
    funext i
    rcases h i with h'|h' <;> simp [h']
  unfold observe
  rw [hn]
  rcases h 0 with h₀|h₀ <;> rcases h 1 with h₁|h₁ <;> rcases h 2 with h₂|h₂ <;>
    simp [cosine, h₀, h₁, h₂, inner_neg_left, inner_neg_right, neg_div]

theorem isometry (e : Space ≃ₗᵢ[ℝ] Space) (v : Triple) :
    observe (e ∘ v) = observe v := by
  simp [observe, cosine, e.inner_map_map]

variable {R : Type*} [TopologicalSpace R] {r₀ : R}

theorem continuous_triple {v : R → Triple} (hv : ∀ i, ContinuousAt (fun r => v r i) r₀)
    (hn : ∀ i, v r₀ i ≠ 0) :
    ContinuousAt (fun r => observe (v r)) r₀ := by
  have hpair (i j : Fin 3) : ContinuousAt (fun r => cosine (v r i) (v r j)) r₀ :=
    ((hv i).inner (𝕜 := ℝ) (hv j)).div ((hv i).norm.mul (hv j).norm)
      (mul_ne_zero (norm_ne_zero_iff.mpr (hn i)) (norm_ne_zero_iff.mpr (hn j)))
  have hlen : ContinuousAt (fun r i => ‖v r i‖) r₀ :=
    continuousAt_pi.mpr (fun i => (hv i).norm)
  have hcos := (hpair 0 1).abs.prodMk ((hpair 0 2).abs.prodMk (hpair 1 2).abs)
  exact hlen.prodMk (hcos.prodMk (((hpair 0 1).mul (hpair 0 2)).mul (hpair 1 2)))

def Labels (e : R → (Space ≃L[ℝ] Space)) (v : R → Triple) (r₀ : R) : Prop :=
  ∀ᶠ r in 𝓝 r₀, ∀ i, v r i = e r ((e r₀).symm (v r₀ i)) ∨
    v r i = -e r ((e r₀).symm (v r₀ i))

theorem continuous_labels {v : R → Triple} {e : R → (Space ≃L[ℝ] Space)}
    (he : ContinuousAt (fun r => (e r).toContinuousLinearMap) r₀)
    (hn : ∀ i, v r₀ i ≠ 0) (hl : Labels e v r₀) :
    ContinuousAt (fun r => observe (v r)) r₀ := by
  let w : R → Triple := fun r i => e r ((e r₀).symm (v r₀ i))
  have hw (i : Fin 3) : ContinuousAt (fun r => w r i) r₀ :=
    he.clm_apply (continuousAt_const (y := (e r₀).symm (v r₀ i)))
  have hw' (i : Fin 3) : w r₀ i ≠ 0 := by simpa [w] using hn i
  refine (continuous_triple hw hw').congr ?_
  filter_upwards [hl] with r hr
  exact (signs hr).symm

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ProbabilityMeasure X} {ν : ι → ProbabilityMeasure X}

/-- Portmanteau with discontinuities on a limiting null set. -/
theorem weak_map {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {f : X → E}
    (h : Tendsto ν l (𝓝 μ))
    (hm : AEMeasurable f (μ : Measure X)) (hn : ∀ i, AEMeasurable f (ν i : Measure X))
    (hc : ∀ᵐ x ∂(μ : Measure X), ContinuousAt f x) :
    Tendsto (fun i => (ν i).map (hn i)) l (𝓝 (μ.map hm)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have he : f ⁻¹' G =ᵐ[(μ : Measure X)] interior (f ⁻¹' G) := by
    filter_upwards [hc] with x hx
    exact propext ⟨fun hfx => mem_interior_iff_mem_nhds.mpr (hx.preimage_mem_nhds
      (hG.mem_nhds hfx)), fun hx' => show x ∈ f ⁻¹' G from interior_subset hx'⟩
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable hm
    hG.measurableSet, Measure.map_apply_of_aemeasurable (hn _) hG.measurableSet]
  rw [measure_congr he]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_interior).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono interior_subset))

variable {π : R → X} {e : R → (Space ≃L[ℝ] Space)}
    {v : R → Triple} {F : X → Observation}

/-- A local system of successive minimizing labels up to signs, on
one lift at each regular point. The topology on X is the shape topology. -/
def Regular (π : R → X) (e : R → (Space ≃L[ℝ] Space)) (v : R → Triple) (x : X) : Prop :=
  ∃ r, π r = x ∧ (∀ i, v r i ≠ 0) ∧ Labels e v r

omit [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
theorem continuous_at_shape (hπ : IsOpenQuotientMap π)
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hf : ∀ r, F (π r) = observe (v r))
    {x : X} (hx : Regular π e v x) : ContinuousAt F x := by
  obtain ⟨r,rfl,hn,hl⟩ := hx
  have hcomp : F ∘ π = fun r => observe (v r) := funext hf
  rw [← hπ.continuousAt_comp_iff, hcomp]
  exact continuous_labels he.continuousAt hn hl

/-- The joint fixed-domain law on lengths and sign-invariant cosine
coordinates. The samples may have any weights and may charge ties. -/
theorem shape_law [MeasurableSingletonClass X]
    (hπ : IsOpenQuotientMap π)
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hf : ∀ r, F (π r) = observe (v r))
    (hreg : ∀ᵐ x ∂(μ : Measure X), Regular π e v x)
    (hm : AEMeasurable F (μ : Measure X))
    (hs : ∀ i, ∃ S : Set X, S.Countable ∧ ∀ᵐ x ∂(ν i : Measure X), x ∈ S)
    (h : Tendsto ν l (𝓝 μ)) :
    ∃ hn : ∀ i, AEMeasurable F (ν i : Measure X),
      Tendsto (fun i => (ν i).map (hn i)) l (𝓝 (μ.map hm)) := by
  have hn (i : ι) : AEMeasurable F (ν i : Measure X) := by
    obtain ⟨S,hS,ha⟩ := hs i
    exact ThreeFiniteSupport.of_countable hS ha F
  exact ⟨hn, weak_map h hm hn (hreg.mono fun _ hx => continuous_at_shape hπ he hf hx)⟩

omit [l.IsCountablyGenerated] in
/-- Fixed thresholds can be imposed on all six observations. Only the
limiting law has to avoid the two event boundaries. -/
theorem conditional_shape {D Q : Set Observation}
    (hπ : IsOpenQuotientMap π)
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hf : ∀ r, F (π r) = observe (v r))
    (hreg : ∀ᵐ x ∂(μ : Measure X), Regular π e v x)
    (h : Tendsto ν l (𝓝 μ))
    (hd : ∀ᵐ x ∂(μ : Measure X), F x ∉ frontier D)
    (hq : ∀ᵐ x ∂(μ : Measure X), F x ∈ D → F x ∉ frontier Q)
    (hp : 0 < (μ : Measure X).real (F ⁻¹' D)) :
    (∀ᶠ i in l, 0 < (ν i : Measure X).real (F ⁻¹' D)) ∧
    Tendsto (fun i => ThreeConditionalPortmanteau.conditional (ν i) (F ⁻¹' D) (F ⁻¹' Q)) l
      (𝓝 (ThreeConditionalPortmanteau.conditional μ (F ⁻¹' D) (F ⁻¹' Q))) := by
  have ha : ∀ᵐ x ∂(μ : Measure X), ContinuousAt F x :=
    hreg.mono fun _ hx => continuous_at_shape hπ he hf hx
  have hnull : ∀ᵐ x ∂(μ : Measure X), x ∉ frontier (F ⁻¹' D) := by
    filter_upwards [ha, hd] with x hx hx' hmem
    exact hx' (ThreeConditionalPortmanteau.frontier_at hx hmem)
  have hz : (μ : Measure X) (frontier (F ⁻¹' D)) = 0 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  refine ThreeConditionalPortmanteau.statistic h hz hp ?_ ?_
  · exact ha.mono fun _ hx _ => hx
  · exact hq.mono fun x hx hy => hx (show x ∈ F ⁻¹' D from interior_subset hy)

end GrossCrossings.Directional.WindowFixed
